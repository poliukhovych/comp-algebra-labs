use std::cmp::max;

fn gcd_i128(mut a: i128, mut b: i128) -> i128 {
    if a < 0 {
        a = -a;
    }
    if b < 0 {
        b = -b;
    }
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn lcm_i128(a: i128, b: i128) -> i128 {
    if a == 0 || b == 0 {
        return 0;
    }
    (a / gcd_i128(a, b)) * b
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Rat {
    num: i128,
    den: i128, // > 0
}

impl Rat {
    fn new(mut num: i128, mut den: i128) -> Self {
        assert_ne!(den, 0);
        if den < 0 {
            num = -num;
            den = -den;
        }
        let g = gcd_i128(num, den);
        Rat {
            num: num / g,
            den: den / g,
        }
    }
    fn zero() -> Self {
        Rat { num: 0, den: 1 }
    }
    fn one() -> Self {
        Rat { num: 1, den: 1 }
    }
    fn add(self, rhs: Rat) -> Rat {
        Rat::new(self.num * rhs.den + rhs.num * self.den, self.den * rhs.den)
    }
    fn sub(self, rhs: Rat) -> Rat {
        Rat::new(self.num * rhs.den - rhs.num * self.den, self.den * rhs.den)
    }
    fn mul(self, rhs: Rat) -> Rat {
        Rat::new(self.num * rhs.num, self.den * rhs.den)
    }
    fn div(self, rhs: Rat) -> Rat {
        assert_ne!(rhs.num, 0);
        Rat::new(self.num * rhs.den, self.den * rhs.num)
    }
    fn is_int(self) -> bool {
        self.num % self.den == 0
    }
    fn as_int(self) -> i128 {
        assert!(self.is_int());
        self.num / self.den
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Poly {
    // coeffs[i] = coefficient for x^i
    coeffs: Vec<i128>,
}

impl Poly {
    fn new(mut c: Vec<i128>) -> Self {
        while c.len() > 1 && *c.last().unwrap() == 0 {
            c.pop();
        }
        Poly { coeffs: c }
    }
    fn zero() -> Self {
        Poly::new(vec![0])
    }
    fn one() -> Self {
        Poly::new(vec![1])
    }
    fn degree(&self) -> isize {
        if self.coeffs.len() == 1 && self.coeffs[0] == 0 {
            -1
        } else {
            (self.coeffs.len() - 1) as isize
        }
    }
    fn lc(&self) -> i128 {
        *self.coeffs.last().unwrap()
    }
    fn is_zero(&self) -> bool {
        self.degree() == -1
    }
    fn eval(&self, x: i128) -> i128 {
        // Horner
        let mut acc = 0i128;
        for &a in self.coeffs.iter().rev() {
            acc = acc * x + a;
        }
        acc
    }
    fn content(&self) -> i128 {
        let mut g = 0i128;
        for &a in &self.coeffs {
            g = gcd_i128(g, a);
        }
        if g < 0 { -g } else { g }
    }
    fn primitive_part(&self) -> (i128, Poly) {
        let cont = self.content();
        if cont == 0 {
            return (0, Poly::zero());
        }
        let mut c = self.coeffs.clone();
        for v in &mut c {
            *v /= cont;
        }
        (cont, Poly::new(c))
    }
    fn neg(&self) -> Poly {
        Poly::new(self.coeffs.iter().map(|&a| -a).collect())
    }
    fn add(&self, rhs: &Poly) -> Poly {
        let n = max(self.coeffs.len(), rhs.coeffs.len());
        let mut c = vec![0i128; n];
        for i in 0..n {
            let a = if i < self.coeffs.len() {
                self.coeffs[i]
            } else {
                0
            };
            let b = if i < rhs.coeffs.len() {
                rhs.coeffs[i]
            } else {
                0
            };
            c[i] = a + b;
        }
        Poly::new(c)
    }
    fn sub(&self, rhs: &Poly) -> Poly {
        let n = max(self.coeffs.len(), rhs.coeffs.len());
        let mut c = vec![0i128; n];
        for i in 0..n {
            let a = if i < self.coeffs.len() {
                self.coeffs[i]
            } else {
                0
            };
            let b = if i < rhs.coeffs.len() {
                rhs.coeffs[i]
            } else {
                0
            };
            c[i] = a - b;
        }
        Poly::new(c)
    }
    fn mul(&self, rhs: &Poly) -> Poly {
        if self.is_zero() || rhs.is_zero() {
            return Poly::zero();
        }
        let mut c = vec![0i128; self.coeffs.len() + rhs.coeffs.len() - 1];
        for i in 0..self.coeffs.len() {
            for j in 0..rhs.coeffs.len() {
                c[i + j] += self.coeffs[i] * rhs.coeffs[j];
            }
        }
        Poly::new(c)
    }

    fn div_rem(&self, d: &Poly) -> Option<(Poly, Poly)> {
        if d.is_zero() {
            return None;
        }
        let n = self.degree();
        let m = d.degree();
        if n < m {
            return Some((Poly::zero(), self.clone()));
        }
        let mut r = self.clone();
        let mut q = vec![0i128; (n - m + 1) as usize];
        let dlc = d.lc();
        while r.degree() >= m && !r.is_zero() {
            let k = (r.degree() - m) as usize;
            let rlc = r.lc();
            if rlc % dlc != 0 {
                return None;
            }
            let t = rlc / dlc;
            q[k] = t;
            let mut sub = vec![0i128; k + d.coeffs.len()];
            for i in 0..d.coeffs.len() {
                sub[i + k] = d.coeffs[i] * t;
            }
            r = r.sub(&Poly::new(sub));
        }
        Some((Poly::new(q), r))
    }

    fn monicish_normalize(&self) -> Poly {
        if self.is_zero() {
            return self.clone();
        }
        if self.lc() < 0 {
            self.neg()
        } else {
            self.clone()
        }
    }
}

fn divisors(n: i128) -> Vec<i128> {
    if n == 0 {
        return vec![0];
    }
    let nabs = if n < 0 { -n } else { n };
    let mut pos = Vec::new();
    let mut d = 1i128;
    while d * d <= nabs {
        if nabs % d == 0 {
            pos.push(d);
            if d * d != nabs {
                pos.push(nabs / d);
            }
        }
        d += 1;
    }
    pos.sort_unstable();
    let mut all = Vec::with_capacity(pos.len() * 2);
    for &p in &pos {
        all.push(p);
        all.push(-p);
    }
    all.sort_unstable();
    all.dedup();
    all
}

fn lagrange_interpolate(xs: &[i128], ys: &[i128]) -> Option<Poly> {
    let n = xs.len();
    assert_eq!(n, ys.len());
    let mut acc: Vec<Rat> = vec![Rat::zero()];

    for i in 0..n {
        let mut basis: Vec<Rat> = vec![Rat::one()]; // 1
        let mut denom = Rat::one();
        for j in 0..n {
            if i == j {
                continue;
            }
            // multiply basis by (x - xj)
            let xj = xs[j];
            let mut nb = vec![Rat::zero(); basis.len() + 1];
            for k in 0..basis.len() {
                nb[k] = nb[k].add(basis[k].mul(Rat::new(-xj, 1)));
                nb[k + 1] = nb[k + 1].add(basis[k]);
            }
            basis = nb;
            denom = denom.mul(Rat::new(xs[i] - xs[j], 1));
        }
        let scale = Rat::new(ys[i], 1).div(denom);
        for k in 0..basis.len() {
            basis[k] = basis[k].mul(scale);
        }
        if basis.len() > acc.len() {
            acc.resize(basis.len(), Rat::zero());
        }
        for k in 0..basis.len() {
            acc[k] = acc[k].add(basis[k]);
        }
    }

    let mut coeffs = Vec::with_capacity(acc.len());
    for r in acc {
        if !r.is_int() {
            return None;
        }
        coeffs.push(r.as_int());
    }
    Some(Poly::new(coeffs))
}

fn try_extract_integer_root(f: &Poly) -> Option<(i128, Poly)> {
    if f.degree() <= 0 {
        return None;
    }
    let c0 = f.coeffs[0];
    for r in divisors(c0) {
        if r == 0 {
            if c0 == 0 {
                let mut q = f.coeffs.clone();
                q.remove(0);
                if q.is_empty() {
                    q.push(0);
                }
                return Some((0, Poly::new(q)));
            }
            continue;
        }
        if f.eval(r) == 0 {
            let d = Poly::new(vec![-r, 1]);
            let (q, rem) = f.div_rem(&d)?;
            if rem.is_zero() {
                return Some((r, q));
            }
        }
    }
    None
}

fn kronecker_factor(f: &Poly) -> Vec<Poly> {
    let (_, mut p) = f.primitive_part();
    p = p.monicish_normalize();
    if p.degree() <= 1 {
        return vec![p];
    }

    // Quickly extract integer linear factors (helps a lot)
    let mut factors: Vec<Poly> = Vec::new();
    loop {
        if let Some((r, q)) = try_extract_integer_root(&p) {
            factors.push(Poly::new(vec![-r, 1])); // (x - r)
            p = q.monicish_normalize();
            if p.degree() <= 1 {
                if p.degree() >= 0 {
                    factors.push(p);
                }
                return combine_same(factors);
            }
        } else {
            break;
        }
    }

    // Kronecker search for a nontrivial factor of degree 2..deg/2
    let deg = p.degree() as usize;
    for rdeg in 2..=deg / 2 {
        let xs: Vec<i128> = (0..=rdeg as i128).collect();
        let vals: Vec<i128> = xs.iter().map(|&x| p.eval(x)).collect();
        let divs: Vec<Vec<i128>> = vals.iter().map(|&v| divisors(v)).collect();

        // enumerate cartesian product of divisor choices
        let mut choice = vec![0usize; divs.len()];
        'outer: loop {
            let ys: Vec<i128> = (0..divs.len()).map(|i| divs[i][choice[i]]).collect();
            if let Some(g) = lagrange_interpolate(&xs, &ys) {
                let g = g.monicish_normalize();
                let gd = g.degree();
                if gd >= 1 && (gd as usize) <= rdeg && (gd as usize) < deg {
                    // leading coefficient of g must divide leading coefficient of p
                    if p.lc() % g.lc() == 0 {
                        if let Some((q, rem)) = p.div_rem(&g) {
                            if rem.is_zero() {
                                // recurse
                                let mut left = kronecker_factor(&g);
                                let mut right = kronecker_factor(&q);
                                left.append(&mut right);
                                return combine_same(left);
                            }
                        }
                    }
                }
            }

            for i in 0..choice.len() {
                choice[i] += 1;
                if choice[i] < divs[i].len() {
                    continue 'outer;
                } else {
                    choice[i] = 0;
                }
            }
            break;
        }
    }

    factors.push(p);
    combine_same(factors)
}

fn combine_same(mut fs: Vec<Poly>) -> Vec<Poly> {
    for f in &mut fs {
        *f = f.monicish_normalize();
    }
    fs.sort_by(|a, b| a.coeffs.cmp(&b.coeffs));
    let mut out = Vec::new();
    for f in fs {
        out.push(f);
    }
    out
}

fn poly_to_string(p: &Poly) -> String {
    if p.is_zero() {
        return "0".into();
    }
    let mut parts = Vec::new();
    for i in (0..p.coeffs.len()).rev() {
        let a = p.coeffs[i];
        if a == 0 {
            continue;
        }
        let sign = if a < 0 { "-" } else { "+" };
        let aa = if a < 0 { -a } else { a };
        let term = match i {
            0 => format!("{}", aa),
            1 => {
                if aa == 1 {
                    "x".into()
                } else {
                    format!("{}x", aa)
                }
            }
            _ => {
                if aa == 1 {
                    format!("x^{}", i)
                } else {
                    format!("{}x^{}", aa, i)
                }
            }
        };
        parts.push((sign.to_string(), term));
    }
    if parts.is_empty() {
        return "0".into();
    }
    let mut s = String::new();
    for (idx, (sgn, term)) in parts.into_iter().enumerate() {
        if idx == 0 {
            if sgn == "-" {
                s.push_str("-");
            }
            s.push_str(&term);
        } else {
            s.push(' ');
            s.push_str(&sgn);
            s.push(' ');
            s.push_str(&term);
        }
    }
    s
}

fn main() {
    // 3x^4 + x^3 - 22x^2 - 4x + 40
    let f1 = Poly::new(vec![40, -4, -22, 1, 3]);
    // x^4 + x^3 - 9x^2 + 11x - 4
    let f2 = Poly::new(vec![-4, 11, -9, 1, 1]);

    for (name, f) in [("f1", f1), ("f2", f2)] {
        println!("{}(x) = {}", name, poly_to_string(&f));
        let facs = kronecker_factor(&f);
        println!("factors:");
        for g in facs {
            println!("  ({})", poly_to_string(&g));
        }
        println!();
    }
}
