//! Minimal zero-dependency RFC 8259 JSON parser for Lean 4 golden vectors.

use crate::error::{PaperError, Result};
use crate::rational::Rational;
use std::collections::BTreeMap;

/// Parsed JSON value tree.
#[derive(Debug, Clone, PartialEq)]
pub enum JsonValue {
    /// JSON `null`.
    Null,
    /// JSON boolean.
    Bool(bool),
    /// Exact signed 128-bit integer.
    Int(i128),
    /// Floating-point number (when decimal point or exponent is present).
    Float(f64),
    /// UTF-8 string.
    Str(String),
    /// Ordered JSON array.
    Array(Vec<JsonValue>),
    /// Key-sorted JSON object.
    Object(BTreeMap<String, JsonValue>),
}

impl JsonValue {
    /// Borrow as an object map.
    #[must_use]
    pub fn as_object(&self) -> Option<&BTreeMap<String, JsonValue>> {
        match self {
            Self::Object(map) => Some(map),
            _ => None,
        }
    }

    /// Borrow as a slice of array elements.
    #[must_use]
    pub fn as_array(&self) -> Option<&[JsonValue]> {
        match self {
            Self::Array(items) => Some(items),
            _ => None,
        }
    }

    /// Borrow as a string slice.
    #[must_use]
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Str(s) => Some(s),
            _ => None,
        }
    }

    /// Extract an exact `i128` integer.
    #[must_use]
    pub fn as_i128(&self) -> Option<i128> {
        match self {
            Self::Int(n) => Some(*n),
            _ => None,
        }
    }

    /// Extract a canonical `{"num": <int>, "den": <uint>}` rational object.
    pub fn as_rational(&self) -> Result<Rational> {
        let obj = self
            .as_object()
            .ok_or_else(|| PaperError::JsonParse("expected rational object".to_string()))?;
        let num = obj
            .get("num")
            .and_then(Self::as_i128)
            .ok_or_else(|| PaperError::JsonParse("missing integer field 'num'".to_string()))?;
        let den = obj
            .get("den")
            .and_then(Self::as_i128)
            .ok_or_else(|| PaperError::JsonParse("missing integer field 'den'".to_string()))?;
        Rational::new(num, den)
    }
}

/// Parse a JSON document from a UTF-8 string.
pub fn parse_json(input: &str) -> Result<JsonValue> {
    let mut parser = Parser {
        bytes: input.as_bytes(),
        pos: 0,
    };
    let val = parser.parse_value()?;
    parser.skip_ws();
    if parser.pos != parser.bytes.len() {
        return Err(PaperError::JsonParse(format!(
            "trailing characters at byte {}",
            parser.pos
        )));
    }
    Ok(val)
}

struct Parser<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Parser<'a> {
    fn skip_ws(&mut self) {
        while let Some(&b) = self.bytes.get(self.pos) {
            if matches!(b, b' ' | b'\t' | b'\r' | b'\n') {
                self.pos += 1;
            } else {
                break;
            }
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn next_byte(&mut self) -> Result<u8> {
        let b = self
            .bytes
            .get(self.pos)
            .copied()
            .ok_or_else(|| PaperError::JsonParse("unexpected end of input".to_string()))?;
        self.pos += 1;
        Ok(b)
    }

    fn parse_value(&mut self) -> Result<JsonValue> {
        self.skip_ws();
        let b = self
            .peek()
            .ok_or_else(|| PaperError::JsonParse("unexpected end of input".to_string()))?;
        match b {
            b'{' => self.parse_object(),
            b'[' => self.parse_array(),
            b'"' => self.parse_string().map(JsonValue::Str),
            b't' => self.parse_literal(b"true", JsonValue::Bool(true)),
            b'f' => self.parse_literal(b"false", JsonValue::Bool(false)),
            b'n' => self.parse_literal(b"null", JsonValue::Null),
            b'-' | b'0'..=b'9' => self.parse_number(),
            other => Err(PaperError::JsonParse(format!(
                "unexpected byte {other} at position {}",
                self.pos
            ))),
        }
    }

    fn parse_literal(&mut self, expected: &[u8], val: JsonValue) -> Result<JsonValue> {
        for &eb in expected {
            let b = self.next_byte()?;
            if b != eb {
                return Err(PaperError::JsonParse("invalid literal".to_string()));
            }
        }
        Ok(val)
    }

    fn parse_string(&mut self) -> Result<String> {
        let quote = self.next_byte()?;
        if quote != b'"' {
            return Err(PaperError::JsonParse("expected '\"'".to_string()));
        }
        let mut out = String::new();
        loop {
            let b = self.next_byte()?;
            match b {
                b'"' => return Ok(out),
                b'\\' => {
                    let esc = self.next_byte()?;
                    match esc {
                        b'"' => out.push('"'),
                        b'\\' => out.push('\\'),
                        b'/' => out.push('/'),
                        b'b' => out.push('\u{0008}'),
                        b'f' => out.push('\u{000C}'),
                        b'n' => out.push('\n'),
                        b'r' => out.push('\r'),
                        b't' => out.push('\t'),
                        _ => {
                            return Err(PaperError::JsonParse(format!(
                                "unsupported escape sequence \\{}",
                                esc as char
                            )));
                        }
                    }
                }
                c => {
                    if c < 0x20 {
                        return Err(PaperError::JsonParse(
                            "unescaped control character in string".to_string(),
                        ));
                    }
                    out.push(c as char);
                }
            }
        }
    }

    fn parse_number(&mut self) -> Result<JsonValue> {
        let start = self.pos;
        if self.peek() == Some(b'-') {
            self.pos += 1;
        }
        while matches!(self.peek(), Some(b'0'..=b'9')) {
            self.pos += 1;
        }
        let mut is_float = false;
        if self.peek() == Some(b'.') {
            is_float = true;
            self.pos += 1;
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        if matches!(self.peek(), Some(b'e' | b'E')) {
            is_float = true;
            self.pos += 1;
            if matches!(self.peek(), Some(b'+' | b'-')) {
                self.pos += 1;
            }
            while matches!(self.peek(), Some(b'0'..=b'9')) {
                self.pos += 1;
            }
        }
        let slice = std::str::from_utf8(&self.bytes[start..self.pos])
            .map_err(|e| PaperError::JsonParse(e.to_string()))?;
        if is_float {
            let f = slice
                .parse::<f64>()
                .map_err(|e| PaperError::JsonParse(e.to_string()))?;
            Ok(JsonValue::Float(f))
        } else {
            let n = slice
                .parse::<i128>()
                .map_err(|e| PaperError::JsonParse(e.to_string()))?;
            Ok(JsonValue::Int(n))
        }
    }

    fn parse_array(&mut self) -> Result<JsonValue> {
        let _ = self.next_byte()?;
        let mut items = Vec::new();
        self.skip_ws();
        if self.peek() == Some(b']') {
            self.pos += 1;
            return Ok(JsonValue::Array(items));
        }
        loop {
            items.push(self.parse_value()?);
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b']' => return Ok(JsonValue::Array(items)),
                _ => return Err(PaperError::JsonParse("expected ',' or ']'".to_string())),
            }
        }
    }

    fn parse_object(&mut self) -> Result<JsonValue> {
        let _ = self.next_byte()?;
        let mut map = BTreeMap::new();
        self.skip_ws();
        if self.peek() == Some(b'}') {
            self.pos += 1;
            return Ok(JsonValue::Object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.next_byte()? != b':' {
                return Err(PaperError::JsonParse("expected ':'".to_string()));
            }
            let val = self.parse_value()?;
            map.insert(key, val);
            self.skip_ws();
            match self.next_byte()? {
                b',' => continue,
                b'}' => return Ok(JsonValue::Object(map)),
                _ => return Err(PaperError::JsonParse("expected ',' or '}'".to_string())),
            }
        }
    }
}
