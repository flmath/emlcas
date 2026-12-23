use crate::ast::{parse_decimal_to_rat, Expr};
use crate::num::{BigInt, BigRat};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InputFormat {
    Auto,
    Mathematica,
    SymPy,
    Eml,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Token {
    Number(BigRat),
    Ident(String),
    StrLit(String),
    Plus,
    Minus,
    Star,
    Slash,
    Pow, // ^ or **
    LParen,
    RParen,
    LBracket,
    RBracket,
    Comma,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParseError {
    pub message: String,
    pub position: usize,
}

impl std::fmt::Display for ParseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Parse error at byte {}: {}", self.position, self.message)
    }
}

impl std::error::Error for ParseError {}

fn tokenize(input: &str) -> Result<Vec<(Token, usize)>, ParseError> {
    let bytes = input.as_bytes();
    let mut i = 0;
    let mut out = Vec::new();
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        let start = i;
        match b {
            b'+' => {
                out.push((Token::Plus, start));
                i += 1;
            }
            b'-' => {
                out.push((Token::Minus, start));
                i += 1;
            }
            b'*' => {
                if i + 1 < bytes.len() && bytes[i + 1] == b'*' {
                    out.push((Token::Pow, start));
                    i += 2;
                } else {
                    out.push((Token::Star, start));
                    i += 1;
                }
            }
            b'/' => {
                out.push((Token::Slash, start));
                i += 1;
            }
            b'^' => {
                out.push((Token::Pow, start));
                i += 1;
            }
            b'(' => {
                out.push((Token::LParen, start));
                i += 1;
            }
            b')' => {
                out.push((Token::RParen, start));
                i += 1;
            }
            b'[' => {
                out.push((Token::LBracket, start));
                i += 1;
            }
            b']' => {
                out.push((Token::RBracket, start));
                i += 1;
            }
            b',' => {
                out.push((Token::Comma, start));
                i += 1;
            }
            b'\'' | b'"' => {
                let quote = b;
                i += 1;
                let s_start = i;
                while i < bytes.len() && bytes[i] != quote {
                    i += 1;
                }
                if i >= bytes.len() {
                    return Err(ParseError {
                        message: "unterminated string literal".into(),
                        position: start,
                    });
                }
                let content = input[s_start..i].to_string();
                i += 1;
                out.push((Token::StrLit(content), start));
            }
            b'0'..=b'9' | b'.' => {
                let int_start = i;
                while i < bytes.len() && bytes[i].is_ascii_digit() {
                    i += 1;
                }
                let int_part = &input[int_start..i];
                let mut frac_part = "";
                let mut has_dot = false;
                if i < bytes.len() && bytes[i] == b'.' {
                    has_dot = true;
                    i += 1;
                    let frac_start = i;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        i += 1;
                    }
                    frac_part = &input[frac_start..i];
                }
                if int_part.is_empty() && frac_part.is_empty() {
                    return Err(ParseError {
                        message: "unexpected '.'".into(),
                        position: start,
                    });
                }
                // Scientific notation only when decimal point was present (avoids misreading Mathematica `2E` as float)
                let mut exp10: i32 = 0;
                if has_dot && i < bytes.len() && (bytes[i] == b'e' || bytes[i] == b'E') {
                    let save = i;
                    i += 1;
                    let mut exp_sign = 1i32;
                    if i < bytes.len() && (bytes[i] == b'+' || bytes[i] == b'-') {
                        if bytes[i] == b'-' {
                            exp_sign = -1;
                        }
                        i += 1;
                    }
                    let exp_start = i;
                    while i < bytes.len() && bytes[i].is_ascii_digit() {
                        i += 1;
                    }
                    if i > exp_start {
                        let ev: i32 = input[exp_start..i].parse().map_err(|_| ParseError {
                            message: "exponent out of range".into(),
                            position: save,
                        })?;
                        exp10 = exp_sign * ev;
                    } else {
                        i = save;
                    }
                }
                let rat = if !has_dot {
                    let bi = BigInt::parse_dec(int_part).ok_or_else(|| ParseError {
                        message: "invalid integer literal".into(),
                        position: start,
                    })?;
                    BigRat::new(bi, BigInt::one())
                } else {
                    let ip = if int_part.is_empty() { "0" } else { int_part };
                    parse_decimal_to_rat(ip, frac_part, exp10).ok_or_else(|| ParseError {
                        message: "invalid decimal literal".into(),
                        position: start,
                    })?
                };
                out.push((Token::Number(rat), start));
            }
            _ if b.is_ascii_alphabetic() || b == b'_' => {
                while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                    i += 1;
                }
                let ident = input[start..i].to_string();
                // Allow SymPy module prefix `sp.exp(...)` or `sympy.log(...)`
                if i < bytes.len() && bytes[i] == b'.' && (ident == "sp" || ident == "sympy" || ident == "math") {
                    i += 1;
                    continue;
                }
                out.push((Token::Ident(ident), start));
            }
            _ => {
                return Err(ParseError {
                    message: format!("unexpected character '{}'", input[start..].chars().next().unwrap()),
                    position: start,
                });
            }
        }
    }
    Ok(out)
}

struct Parser {
    tokens: Vec<(Token, usize)>,
    pos: usize,
    format: InputFormat,
    var_name: String,
}

impl Parser {
    fn peek(&self) -> Option<&Token> {
        self.tokens.get(self.pos).map(|(t, _)| t)
    }

    fn cur_offset(&self) -> usize {
        self.tokens.get(self.pos).map(|(_, o)| *o).unwrap_or_else(|| {
            self.tokens.last().map(|(_, o)| *o + 1).unwrap_or(0)
        })
    }

    fn next(&mut self) -> Option<(Token, usize)> {
        if self.pos < self.tokens.len() {
            let item = self.tokens[self.pos].clone();
            self.pos += 1;
            Some(item)
        } else {
            None
        }
    }

    fn expect(&mut self, expected: &Token) -> Result<(), ParseError> {
        let off = self.cur_offset();
        match self.next() {
            Some((ref tok, _)) if tok == expected => Ok(()),
            Some((tok, pos)) => Err(ParseError {
                message: format!("expected {:?}, found {:?}", expected, tok),
                position: pos,
            }),
            None => Err(ParseError {
                message: format!("expected {:?}, found end of input", expected),
                position: off,
            }),
        }
    }

    fn can_start_implicit_mul(&self) -> bool {
        if self.format == InputFormat::Eml {
            return false;
        }
        matches!(self.peek(), Some(Token::Ident(_)) | Some(Token::LParen) | Some(Token::Number(_)))
    }

    fn parse_expr(&mut self, min_bp: u8) -> Result<Expr, ParseError> {
        let mut lhs = self.parse_prefix()?;

        loop {
            // Explicit binary operators or implicit multiplication (Mathematica `2 x`, `(x+1)(x-1)`)
            enum Op {
                Add,
                Sub,
                Mul,
                Div,
                Pow,
                ImplicitMul,
            }

            let (op, lbp, rbp) = match self.peek() {
                Some(Token::Plus) => (Op::Add, 10, 11),
                Some(Token::Minus) => (Op::Sub, 10, 11),
                Some(Token::Star) => (Op::Mul, 20, 21),
                Some(Token::Slash) => (Op::Div, 20, 21),
                Some(Token::Pow) => (Op::Pow, 40, 30), // right-assoc + allows unary minus on RHS
                _ if self.can_start_implicit_mul() => (Op::ImplicitMul, 20, 21),
                _ => break,
            };

            if lbp < min_bp {
                break;
            }

            if !matches!(op, Op::ImplicitMul) {
                self.next();
            }

            let rhs = self.parse_expr(rbp)?;
            lhs = match op {
                Op::Add => Expr::add(lhs, rhs),
                Op::Sub => Expr::sub(lhs, rhs),
                Op::Mul | Op::ImplicitMul => Expr::mul(lhs, rhs),
                Op::Div => Expr::div(lhs, rhs),
                Op::Pow => Expr::pow(lhs, rhs),
            };
        }

        Ok(lhs)
    }

    fn parse_prefix(&mut self) -> Result<Expr, ParseError> {
        let off = self.cur_offset();
        let (tok, pos) = self.next().ok_or(ParseError {
            message: "unexpected end of expression".into(),
            position: off,
        })?;

        match tok {
            Token::Plus => self.parse_expr(30),
            Token::Minus => Ok(Expr::neg(self.parse_expr(30)?)),
            Token::Number(r) => {
                if self.format == InputFormat::Eml && r != BigRat::one() {
                    return Err(ParseError {
                        message: "strict EML grammar allows only constant `1`, variable `x`, and `eml(L, R)`".into(),
                        position: pos,
                    });
                }
                Ok(Expr::Rat(r))
            }
            Token::LParen => {
                let inner = self.parse_expr(0)?;
                self.expect(&Token::RParen)?;
                Ok(inner)
            }
            Token::Ident(name) => self.parse_ident_or_call(name, pos),
            other => Err(ParseError {
                message: format!("unexpected token {:?}", other),
                position: pos,
            }),
        }
    }

    fn parse_call_args(&mut self, close: Token) -> Result<Vec<Expr>, ParseError> {
        let mut args = Vec::new();
        if self.peek() == Some(&close) {
            self.next();
            return Ok(args);
        }
        loop {
            if let Some(Token::StrLit(s)) = self.peek().cloned() {
                let (_, pos) = self.next().unwrap();
                if s == self.var_name {
                    args.push(Expr::Var);
                } else {
                    return Err(ParseError {
                        message: format!("unsupported symbol '{}'; expected '{}'", s, self.var_name),
                        position: pos,
                    });
                }
            } else {
                args.push(self.parse_expr(0)?);
            }
            if self.peek() == Some(&Token::Comma) {
                self.next();
            } else {
                break;
            }
        }
        self.expect(&close)?;
        Ok(args)
    }

    fn parse_ident_or_call(&mut self, name: String, pos: usize) -> Result<Expr, ParseError> {
        // Function call with `(` (SymPy / EML) or `[` (Mathematica)
        let is_bracket_call = self.peek() == Some(&Token::LBracket);
        let is_paren_call = self.peek() == Some(&Token::LParen) && self.is_known_function(&name);

        if is_bracket_call || is_paren_call {
            if is_bracket_call && self.format == InputFormat::SymPy {
                return Err(ParseError {
                    message: format!("square-bracket call `{}[...]` is Mathematica syntax, not SymPy", name),
                    position: pos,
                });
            }
            if is_paren_call && self.format == InputFormat::Mathematica {
                // Note: In Mathematica `x (y + 1)` is multiplication; `is_known_function` only matches capitalized/known functions,
                // and in strict Mathematica mode function calls must use `[...]`.
                return Err(ParseError {
                    message: format!("Mathematica function `{}` must use square brackets `[...]`", name),
                    position: pos,
                });
            }
            let close = if is_bracket_call { Token::RBracket } else { Token::RParen };
            self.next(); // consume `(` or `[`
            let args = self.parse_call_args(close)?;
            return self.build_function_call(&name, args, pos);
        }

        // Bare identifier (variable or constant)
        if name == self.var_name {
            return Ok(Expr::Var);
        }
        if self.format == InputFormat::Eml {
            return Err(ParseError {
                message: format!("unexpected identifier `{}` in strict EML mode", name),
                position: pos,
            });
        }
        match name.as_str() {
            "E" => Ok(Expr::ConstE),
            "e" if self.format != InputFormat::Mathematica => Ok(Expr::ConstE),
            "Pi" if self.format != InputFormat::SymPy => Ok(Expr::ConstPi),
            "pi" if self.format != InputFormat::Mathematica => Ok(Expr::ConstPi),
            "I" => Ok(Expr::ConstI),
            "j" if self.format == InputFormat::SymPy => Ok(Expr::ConstI),
            _ => Err(ParseError {
                message: format!("unknown symbol or unsupported variable `{}` (expected `{}`)", name, self.var_name),
                position: pos,
            }),
        }
    }

    fn is_known_function(&self, name: &str) -> bool {
        matches!(
            name,
            "eml" | "EML" | "Eml"
                | "exp" | "Exp"
                | "log" | "Log" | "ln" | "Ln"
                | "sin" | "Sin" | "cos" | "Cos" | "tan" | "Tan"
                | "sec" | "Sec" | "csc" | "Csc" | "cot" | "Cot"
                | "sinh" | "Sinh" | "cosh" | "Cosh" | "tanh" | "Tanh"
                | "asin" | "ArcSin" | "acos" | "ArcCos" | "atan" | "ArcTan"
                | "asec" | "ArcSec" | "acsc" | "ArcCsc" | "acot" | "ArcCot"
                | "asinh" | "ArcSinh" | "acosh" | "ArcCosh" | "atanh" | "ArcTanh"
                | "sqrt" | "Sqrt"
                | "Add" | "Plus" | "Subtract" | "Minus"
                | "Mul" | "Times" | "Divide"
                | "Pow" | "Power"
                | "Rational" | "Integer" | "Symbol"
        )
    }

    fn build_function_call(&mut self, name: &str, mut args: Vec<Expr>, pos: usize) -> Result<Expr, ParseError> {
        let need_arity = |n: usize, len: usize| -> Result<(), ParseError> {
            if len != n {
                Err(ParseError {
                    message: format!("function `{}` expects {} argument(s), got {}", name, n, len),
                    position: pos,
                })
            } else {
                Ok(())
            }
        };

        if self.format == InputFormat::Eml && !matches!(name, "eml" | "EML" | "Eml") {
            return Err(ParseError {
                message: format!("only `eml(L, R)` is allowed in strict EML mode, found `{}`", name),
                position: pos,
            });
        }

        match name {
            "eml" | "EML" | "Eml" => {
                need_arity(2, args.len())?;
                let r = args.pop().unwrap();
                let l = args.pop().unwrap();
                Ok(Expr::Eml(Box::new(l), Box::new(r)))
            }
            "exp" | "Exp" => {
                need_arity(1, args.len())?;
                Ok(Expr::exp(args.pop().unwrap()))
            }
            "ln" | "Ln" => {
                need_arity(1, args.len())?;
                Ok(Expr::ln(args.pop().unwrap()))
            }
            "log" => {
                // SymPy: log(x) or log(x, base)
                if args.len() == 1 {
                    Ok(Expr::ln(args.pop().unwrap()))
                } else if args.len() == 2 {
                    let base = args.pop().unwrap();
                    let val = args.pop().unwrap();
                    Ok(Expr::div(Expr::ln(val), Expr::ln(base)))
                } else {
                    Err(ParseError {
                        message: "log expects 1 or 2 arguments".into(),
                        position: pos,
                    })
                }
            }
            "Log" => {
                // Mathematica: Log[x] or Log[base, x]!
                if args.len() == 1 {
                    Ok(Expr::ln(args.pop().unwrap()))
                } else if args.len() == 2 {
                    let val = args.pop().unwrap();
                    let base = args.pop().unwrap();
                    Ok(Expr::div(Expr::ln(val), Expr::ln(base)))
                } else {
                    Err(ParseError {
                        message: "Log expects 1 or 2 arguments".into(),
                        position: pos,
                    })
                }
            }
            "sin" | "Sin" => {
                need_arity(1, args.len())?;
                Ok(Expr::Sin(Box::new(args.pop().unwrap())))
            }
            "cos" | "Cos" => {
                need_arity(1, args.len())?;
                Ok(Expr::Cos(Box::new(args.pop().unwrap())))
            }
            "tan" | "Tan" => {
                need_arity(1, args.len())?;
                Ok(Expr::Tan(Box::new(args.pop().unwrap())))
            }
            "sec" | "Sec" => {
                need_arity(1, args.len())?;
                Ok(Expr::div(Expr::one(), Expr::Cos(Box::new(args.pop().unwrap()))))
            }
            "csc" | "Csc" => {
                need_arity(1, args.len())?;
                Ok(Expr::div(Expr::one(), Expr::Sin(Box::new(args.pop().unwrap()))))
            }
            "cot" | "Cot" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                Ok(Expr::div(Expr::Cos(Box::new(u.clone())), Expr::Sin(Box::new(u))))
            }
            "sinh" | "Sinh" => {
                need_arity(1, args.len())?;
                Ok(Expr::Sinh(Box::new(args.pop().unwrap())))
            }
            "cosh" | "Cosh" => {
                need_arity(1, args.len())?;
                Ok(Expr::Cosh(Box::new(args.pop().unwrap())))
            }
            "tanh" | "Tanh" => {
                need_arity(1, args.len())?;
                Ok(Expr::Tanh(Box::new(args.pop().unwrap())))
            }
            "asin" | "ArcSin" => {
                need_arity(1, args.len())?;
                Ok(Expr::Asin(Box::new(args.pop().unwrap())))
            }
            "acos" | "ArcCos" => {
                need_arity(1, args.len())?;
                Ok(Expr::Acos(Box::new(args.pop().unwrap())))
            }
            "atan" | "ArcTan" => {
                need_arity(1, args.len())?;
                Ok(Expr::Atan(Box::new(args.pop().unwrap())))
            }
            "asec" | "ArcSec" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                Ok(Expr::Acos(Box::new(Expr::div(Expr::one(), u))))
            }
            "acsc" | "ArcCsc" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                Ok(Expr::Asin(Box::new(Expr::div(Expr::one(), u))))
            }
            "acot" | "ArcCot" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                Ok(Expr::Atan(Box::new(Expr::div(Expr::one(), u))))
            }
            "asinh" | "ArcSinh" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                let rad = Expr::Sqrt(Box::new(Expr::add(Expr::one(), Expr::pow(u.clone(), Expr::int(2)))));
                Ok(Expr::ln(Expr::add(u, rad)))
            }
            "acosh" | "ArcCosh" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                let rad = Expr::Sqrt(Box::new(Expr::sub(Expr::pow(u.clone(), Expr::int(2)), Expr::one())));
                Ok(Expr::ln(Expr::add(u, rad)))
            }
            "atanh" | "ArcTanh" => {
                need_arity(1, args.len())?;
                let u = args.pop().unwrap();
                let ratio = Expr::div(Expr::add(Expr::one(), u.clone()), Expr::sub(Expr::one(), u));
                Ok(Expr::div(Expr::ln(ratio), Expr::int(2)))
            }
            "sqrt" | "Sqrt" => {
                need_arity(1, args.len())?;
                Ok(Expr::Sqrt(Box::new(args.pop().unwrap())))
            }
            "Add" | "Plus" => {
                let mut acc = Expr::zero();
                for a in args {
                    acc = Expr::add(acc, a);
                }
                Ok(acc)
            }
            "Subtract" => {
                need_arity(2, args.len())?;
                let b = args.pop().unwrap();
                let a = args.pop().unwrap();
                Ok(Expr::sub(a, b))
            }
            "Minus" => {
                need_arity(1, args.len())?;
                Ok(Expr::neg(args.pop().unwrap()))
            }
            "Mul" | "Times" => {
                let mut acc = Expr::one();
                for a in args {
                    acc = Expr::mul(acc, a);
                }
                Ok(acc)
            }
            "Divide" => {
                need_arity(2, args.len())?;
                let b = args.pop().unwrap();
                let a = args.pop().unwrap();
                Ok(Expr::div(a, b))
            }
            "Pow" | "Power" => {
                need_arity(2, args.len())?;
                let b = args.pop().unwrap();
                let a = args.pop().unwrap();
                Ok(Expr::pow(a, b))
            }
            "Rational" => {
                need_arity(2, args.len())?;
                let b = args.pop().unwrap();
                let a = args.pop().unwrap();
                Ok(Expr::div(a, b))
            }
            "Integer" | "Symbol" => {
                need_arity(1, args.len())?;
                Ok(args.pop().unwrap())
            }
            _ => Err(ParseError {
                message: format!("unsupported function `{}`", name),
                position: pos,
            }),
        }
    }
}

/// Parse an input string from Mathematica, SymPy, or raw EML notation into an `Expr`.
pub fn parse_expr(input: &str, format: InputFormat) -> Result<Expr, ParseError> {
    parse_expr_with_var(input, format, "x")
}

pub fn parse_expr_with_var(input: &str, format: InputFormat, var_name: &str) -> Result<Expr, ParseError> {
    let tokens = tokenize(input)?;
    let mut parser = Parser {
        tokens,
        pos: 0,
        format,
        var_name: var_name.to_string(),
    };
    let expr = parser.parse_expr(0)?;
    if let Some((tok, pos)) = parser.next() {
        return Err(ParseError {
            message: format!("unexpected trailing token {:?}", tok),
            position: pos,
        });
    }
    Ok(expr)
}
