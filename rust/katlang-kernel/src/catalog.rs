//! Exact names and [clause-head equivalence][law] use first occurrence
//! indices. Sorted runs double on merge. Each comparison inspects the
//! original key and there are no hash collisions or recursive tree drops.
//!
//! [law]: https://github.com/katlangorg/katlangnet/blob/572356ded0acf1957603f9c0c3dfc720b422ef79/docs/design/language-rules/sequences-lists-and-calls.md#structural-patterns

#![warn(clippy::arithmetic_side_effects)]

use crate::source::Span;

/// The number stream is in encounter order. Its positions, signs and
/// reduced scales are all recorded in the accompanying symbol stream.
pub(crate) struct Key {
    pub(crate) symbols: Vec<usize>,
    pub(crate) coefficients: Vec<u128>,
}

impl Key {
    pub(crate) fn new() -> Self {
        Self {
            symbols: Vec::new(),
            coefficients: Vec::new(),
        }
    }

    pub(crate) fn text(&mut self, text: &[u16], span: Span) {
        let Some(units) = text.get(span.start.0..span.end.0) else {
            unreachable!("invariant: the spelling comes from the same document")
        };
        self.symbols.push(units.len());
        for &u in units {
            self.symbols.push(usize::from(u));
        }
    }

    pub(crate) fn name(text: &[u16], span: Span) -> Self {
        let mut key = Self::new();
        key.text(text, span);
        key
    }
}

enum Order {
    Before,
    Equal,
    After,
}

fn symbols(a: &[usize], b: &[usize]) -> Order {
    let mut i = 0usize;
    loop {
        match (a.get(i), b.get(i)) {
            (None, None) => return Order::Equal,
            (None, Some(_)) => return Order::Before,
            (Some(_), None) => return Order::After,
            (Some(&x), Some(&y)) => {
                if x < y {
                    return Order::Before;
                }
                if x > y {
                    return Order::After;
                }
            }
        }
        i = i.saturating_add(1);
    }
}

fn coefficients(a: &[u128], b: &[u128]) -> Order {
    let mut i = 0usize;
    loop {
        match (a.get(i), b.get(i)) {
            (None, None) => return Order::Equal,
            (None, Some(_)) => return Order::Before,
            (Some(_), None) => return Order::After,
            (Some(&x), Some(&y)) => {
                if x < y {
                    return Order::Before;
                }
                if x > y {
                    return Order::After;
                }
            }
        }
        i = i.saturating_add(1);
    }
}

fn order(left: &Key, right: &Key) -> Order {
    match symbols(&left.symbols, &right.symbols) {
        Order::Equal => coefficients(&left.coefficients, &right.coefficients),
        Order::Before => Order::Before,
        Order::After => Order::After,
    }
}

fn key_at(keys: &[Key], i: usize) -> &Key {
    let Some(k) = keys.get(i) else {
        unreachable!("invariant: a run contains only inserted keys")
    };
    k
}

fn locate(keys: &[Key], run: &[usize], key: &Key) -> Option<usize> {
    let mut after = run.len();
    let mut first = 0usize;
    loop {
        if first >= after {
            return None;
        }
        let middle = first.saturating_add(after.saturating_sub(first) / 2);
        let Some(&id) = run.get(middle) else {
            unreachable!("invariant: binary search reads inside its interval")
        };
        match order(key_at(keys, id), key) {
            Order::Equal => return Some(id),
            Order::Before => first = middle.saturating_add(1),
            Order::After => after = middle,
        }
    }
}

enum Pick {
    Left(usize),
    Right(usize),
    Done,
}

fn earlier(keys: &[Key], first: Option<&usize>, second: Option<&usize>) -> Pick {
    match (first, second) {
        (None, None) => Pick::Done,
        (None, Some(&b)) => Pick::Right(b),
        (Some(&a), None) => Pick::Left(a),
        (Some(&a), Some(&b)) => {
            if matches!(order(key_at(keys, a), key_at(keys, b)), Order::Before) {
                Pick::Left(a)
            } else {
                Pick::Right(b)
            }
        }
    }
}

fn merge(keys: &[Key], left: &[usize], right: &[usize]) -> Vec<usize> {
    let mut out = Vec::new();
    let mut i = 0usize;
    let mut j = 0usize;
    loop {
        match earlier(keys, left.get(i), right.get(j)) {
            Pick::Done => return out,
            Pick::Left(id) => {
                out.push(id);
                i = i.saturating_add(1);
            }
            Pick::Right(id) => {
                out.push(id);
                j = j.saturating_add(1);
            }
        }
    }
}

pub(crate) struct Catalog {
    keys: Vec<Key>,
    runs: Vec<Vec<usize>>,
}

impl Catalog {
    pub(crate) fn new() -> Self {
        Self {
            keys: Vec::new(),
            runs: Vec::new(),
        }
    }

    pub(crate) fn find(&self, key: &Key) -> Option<usize> {
        for run in self.runs.iter() {
            if let Some(i) = locate(&self.keys, run, key) {
                return Some(i);
            }
        }
        None
    }

    fn extend(&mut self, mut carry: Vec<usize>) {
        let mut level = 0usize;
        loop {
            let Some(run) = self.runs.get_mut(level) else {
                self.runs.push(carry);
                return;
            };
            if run.is_empty() {
                *run = carry;
                return;
            }
            carry = merge(&self.keys, run, &carry);
            *run = Vec::new();
            level = level.saturating_add(1);
        }
    }

    #[expect(
        clippy::vec_init_then_push,
        reason = "K2: vec![id] introduces an opaque MaybeUninit in the pinned extraction"
    )]
    pub(crate) fn intern(&mut self, key: Key) -> (usize, bool) {
        if let Some(id) = self.find(&key) {
            return (id, false);
        }
        let id = self.keys.len();
        self.keys.push(key);
        let mut carry = Vec::with_capacity(1);
        carry.push(id);
        self.extend(carry);
        (id, true)
    }
}

/// One value per exact key. The first value of a key is final.
pub(crate) struct Table<T> {
    keys: Catalog,
    values: Vec<T>,
}

impl<T> Table<T> {
    pub(crate) fn new() -> Self {
        Self {
            keys: Catalog::new(),
            values: Vec::new(),
        }
    }

    pub(crate) fn len(&self) -> usize {
        self.values.len()
    }

    pub(crate) fn get(&self, key: &Key) -> Option<&T> {
        if let Some(i) = self.keys.find(key) {
            return self.values.get(i);
        }
        None
    }

    pub(crate) fn insert(&mut self, key: Key, value: T) {
        if self.keys.intern(key).1 {
            self.values.push(value);
        }
    }
}
