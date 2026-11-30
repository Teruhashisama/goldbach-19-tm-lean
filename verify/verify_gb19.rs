// Independent Rust verifier for goldbach_19_k14_boot (19-state, 2-symbol Goldbach TM).
// Verifies:
//  1. Exact TNF & 0-start encoding
//  2. 50-step blank-tape bootstrap to pairCfg(2, 2)
//  3. Exhaustive [1..50] x [2..50] = 2,450 candidate-pair macro transitions
//  4. Blank-tape natural evolution through n = 300 (-> n = 302, 605,527,702 steps, 37/37 transitions active)
//     (pass `--fast` to stop at n = 120 in ~0.05s)

use std::env;

const TRANS_STR: &str =
    "0:1L10 1L0, 1:0R12 0L1, 2:--- 1R3, 3:0R14 0L4, 4:1L18 1L13, \
     5:1R12 0L5, 6:1R6 0R7, 7:1R8 1R7, 8:0L0 0L11, 9:1L16 1R2, \
     10:1R15 1R9, 11:1L5 1L11, 12:0R6 1L1, 13:0L1 0L13, 14:0R4 0R9, \
     15:0R17 1R15, 16:0R3 0L10, 17:0L9 1L4, 18:1L8 0L16";

const EXPECTED_TNF: &str =
    "1LK1LA_0RM0LB_---1RD_0RO0LE_1LS1LN_1RM0LF_1RG0RH_1RI1RH_0LA0LL_1LQ1RC_1RP1RJ_1LF1LL_0RG1LB_0LB0LN_0RE0RJ_0RR1RP_0RD0LK_0LJ1LE_1LI0LQ";

#[derive(Clone, Copy)]
struct Rule {
    w: u8,
    d: i32,
    ns: i8, // -1 = HALT
}

fn parse_tm(s: &str) -> [Rule; 38] {
    let mut rules = [Rule { w: 0, d: 0, ns: -1 }; 38];
    for part in s.split(',') {
        let mut kv = part.trim().split(':');
        let st: usize = kv.next().unwrap().trim().parse().unwrap();
        let toks: Vec<&str> = kv.next().unwrap().trim().split_whitespace().collect();
        for (sym, tok) in toks.iter().enumerate() {
            let idx = st * 2 + sym;
            if *tok == "---" {
                rules[idx] = Rule { w: 0, d: 0, ns: -1 };
            } else {
                let bytes = tok.as_bytes();
                let w = bytes[0] - b'0';
                let d = if bytes[1] == b'L' { -1 } else { 1 };
                let ns: i8 = tok[2..].parse().unwrap();
                rules[idx] = Rule { w, d, ns };
            }
        }
    }
    rules
}

fn to_tnf(rules: &[Rule; 38]) -> String {
    let mut parts = Vec::with_capacity(19);
    for st in 0..19 {
        let mut s = String::new();
        for sym in 0..2 {
            let r = rules[st * 2 + sym];
            if r.ns < 0 {
                s.push_str("---");
            } else {
                s.push(if r.w == 1 { '1' } else { '0' });
                s.push(if r.d < 0 { 'L' } else { 'R' });
                s.push((b'A' + r.ns as u8) as char);
            }
        }
        parts.push(s);
    }
    parts.join("_")
}

fn is_prime(n: usize) -> bool {
    if n < 2 {
        return false;
    }
    let mut d = 2;
    while d * d <= n {
        if n % d == 0 {
            return false;
        }
        d += 1;
    }
    true
}

fn main() {
    let fast = env::args().any(|a| a == "--fast");
    let rules = parse_tm(TRANS_STR);

    // 1. TNF check
    let tnf = to_tnf(&rules);
    assert_eq!(tnf, EXPECTED_TNF, "TNF mismatch");
    println!("[PASS] TNF string verified: {}", tnf);

    const OFFSET: usize = 2048;
    const SIZE: usize = 8192;

    // 2. 50-step bootstrap check
    {
        let mut tape = vec![0u8; SIZE];
        let mut head: i32 = OFFSET as i32;
        let mut state: usize = 0;
        for t in 0..50 {
            let r = rules[state * 2 + tape[head as usize] as usize];
            assert!(r.ns >= 0, "Unexpected halt at boot step {}", t);
            tape[head as usize] = r.w;
            head += r.d;
            state = r.ns as usize;
        }
        assert_eq!(state, 14, "Expected state 14 after 50 steps");
        let h = head as usize;
        let exp = [1u8, 1, 1, 0, 1, 1, 1];
        for i in 0..SIZE {
            let want = if i >= h && i < h + exp.len() { exp[i - h] } else { 0 };
            assert_eq!(tape[i], want, "Boot tape mismatch at {}", i);
        }
        println!("[PASS] 50-step blank-tape bootstrap -> pairCfg(2, 2) at head={}", head - OFFSET as i32);
    }

    // 3. Exhaustive [1..50] x [2..50] macro-step check
    {
        let mut tape = vec![0u8; SIZE];
        let mut checked = 0usize;
        for p in 1..=50usize {
            for q in 2..=50usize {
                for cell in &mut tape[OFFSET - 16..OFFSET + p + q + 24] {
                    *cell = 0;
                }
                for i in 0..=p {
                    tape[OFFSET + i] = 1;
                }
                for i in (p + 2)..=(p + 2 + q) {
                    tape[OFFSET + i] = 1;
                }
                let mut head = OFFSET as i32;
                let mut state = 14usize;
                let mut steps = 0usize;
                let mut done = false;
                while steps < 500_000 {
                    let h = head as usize;
                    if steps > 0 && state == 14 && tape[h] == 1 && tape[h - 1] == 0 && tape[h - 2] == 0 {
                        let mut i = h;
                        while tape[i] == 1 { i += 1; }
                        let p2 = i - h - 1;
                        if tape[i] == 0 && tape[i + 1] == 1 {
                            let mut j = i + 1;
                            while tape[j] == 1 { j += 1; }
                            let q2 = j - (i + 1) - 1;
                            let clean = tape[OFFSET - 16..h].iter().all(|&b| b == 0)
                                && tape[j..OFFSET + p + q + 24].iter().all(|&b| b == 0);
                            if clean {
                                let (exp_p, exp_q) = if is_prime(p) && is_prime(q) {
                                    (p + q, 2)
                                } else {
                                    (p - 1, q + 1)
                                };
                                assert_eq!((p2, q2), (exp_p, exp_q), "Mismatch on ({},{})", p, q);
                                done = true;
                                break;
                            }
                        }
                    }
                    let r = rules[state * 2 + tape[h] as usize];
                    if r.ns < 0 {
                        assert_eq!((p, steps, state, tape[h]), (1, 2, 2, 0), "Unexpected halt on ({},{})", p, q);
                        done = true;
                        break;
                    }
                    tape[h] = r.w;
                    head += r.d;
                    state = r.ns as usize;
                    steps += 1;
                }
                assert!(done, "Timeout on ({},{})", p, q);
                checked += 1;
            }
        }
        println!("[PASS] Exhaustive pairCfg verification on [1..50] x [2..50]: {}/{} pairs exact.", checked, checked);
    }

    // 4. Blank-tape natural evolution (up to n = 120 in --fast mode, or n = 302 full benchmark)
    let target_n = if fast { 120usize } else { 302usize };
    {
        let mut tape = vec![0u8; SIZE];
        let mut used = [false; 38];
        let mut head = OFFSET as i32;
        let mut state = 0usize;
        let mut steps: u64 = 0;
        let mut next_n = 4usize;

        loop {
            let h = head as usize;
            if steps >= 50 && state == 14 && tape[h] == 1 && tape[h - 1] == 0 && tape[h - 2] == 0 {
                let mut i = h;
                while tape[i] == 1 { i += 1; }
                if tape[i] == 0 && tape[i + 1] == 1 {
                    let mut j = i + 1;
                    while tape[j] == 1 { j += 1; }
                    if tape[j] == 0 && tape[j + 1] == 0 {
                        let p = i - h - 1;
                        let q = j - (i + 1) - 1;
                        if q == 2 && p + q == next_n {
                            if matches!(next_n, 4 | 42 | 102 | 120 | 202 | 302) {
                                println!("       milestone n={:3} reached at step {}", next_n, steps);
                            }
                            if next_n == target_n {
                                break;
                            }
                            next_n += 2;
                        }
                    }
                }
            }
            let idx = state * 2 + tape[h] as usize;
            let r = rules[idx];
            assert!(r.ns >= 0, "Unexpected halt at step {}", steps);
            used[idx] = true;
            tape[h] = r.w;
            head += r.d;
            state = r.ns as usize;
            steps += 1;
        }
        let active = used.iter().filter(|&&b| b).count();
        assert_eq!(active, 37, "Expected 37 active transitions");
        assert!(!used[4], "Transition (2,0) must be the unique unused halting edge");
        println!("[PASS] Natural blank-tape evolution through n={}: {} steps, 37/37 non-halting transitions active.", target_n, steps);
    }
}
