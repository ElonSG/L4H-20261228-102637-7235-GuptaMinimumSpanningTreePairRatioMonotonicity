fn next_order(edges: &mut [(usize, usize)]) -> bool {
    let Some(pivot) = (0..edges.len().saturating_sub(1))
        .rev()
        .find(|&i| edges[i] < edges[i + 1])
    else {
        return false;
    };
    let successor = (pivot + 1..edges.len())
        .rev()
        .find(|&i| edges[i] > edges[pivot])
        .unwrap();
    edges.swap(pivot, successor);
    edges[pivot + 1..].reverse();
    true
}

fn check(n: usize, expected_adjacent: u64, expected_disjoint: u64) {
    let mut edges: Vec<_> = (0..n)
        .flat_map(|x| (x + 1..n).map(move |y| (x, y)))
        .collect();
    let mut adjacent = 0u64;
    let mut disjoint = 0u64;
    let mut adjacent_total = 0u64;
    let mut disjoint_total = 0u64;
    let mut orders = 0u64;
    loop {
        let mut parts: [usize; 5] = [0, 1, 2, 3, 4];
        let mut chosen = [(0usize, 0usize); 4];
        let mut count = 0;
        for &(x, y) in &edges {
            let from = parts[y];
            let to = parts[x];
            if from == to {
                continue;
            }
            for entry in parts.iter_mut().take(n) {
                if *entry == from {
                    *entry = to;
                }
            }
            chosen[count] = (x, y);
            count += 1;
        }
        assert_eq!(count, n - 1);
        let chosen = &chosen[..count];
        adjacent += u64::from(chosen.contains(&(0, 1)) && chosen.contains(&(0, 2)));
        disjoint += u64::from(chosen.contains(&(0, 1)) && chosen.contains(&(2, 3)));
        for (i, &(a, b)) in chosen.iter().enumerate() {
            for &(c, d) in &chosen[i + 1..] {
                if a == c || a == d || b == c || b == d {
                    adjacent_total += 2;
                } else {
                    disjoint_total += 2;
                }
            }
        }
        orders += 1;
        if !next_order(&mut edges) {
            break;
        }
    }
    assert_eq!(orders, (1..=edges.len() as u64).product());
    assert_eq!(adjacent, expected_adjacent);
    assert_eq!(disjoint, expected_disjoint);
    let n = n as u64;
    let adjacent_possible = n * (n - 1) * (n - 2);
    let disjoint_possible = adjacent_possible * (n - 3) / 4;
    assert_eq!(adjacent_total, adjacent * adjacent_possible);
    assert_eq!(disjoint_total, disjoint * disjoint_possible);
    assert_eq!(adjacent_total + disjoint_total, orders * (n - 1) * (n - 2));
    println!("K{n}: {orders} rankings, frozen pair counts {adjacent} adjacent and {disjoint} disjoint");
}

fn main() {
    check(3, 2, 0);
    check(4, 136, 176);
    check(5, 441_120, 569_280);
}
