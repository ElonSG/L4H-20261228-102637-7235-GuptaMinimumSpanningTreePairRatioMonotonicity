import GuptaFiniteComparison
import Mathlib.Data.Int.Bitwise

namespace GuptaComponentIntegral

def packedTerms (previous : Array ℤ) (width n : ℕ) : ℤ × ℤ :=
  (List.range (n-1)).foldl (fun (connected,weighted) index =>
    let k := index+1
    let value := previous[k]!
    let shift := width*(k*(n-k))
    let connectedTerm := ((Nat.fast_choose (n-1) (k-1) : ℤ)*value) <<< shift
    let weightedTerm := if k < 2 then 0 else ((Nat.fast_choose (n-1) k : ℤ)*value) <<< shift
    (connected-connectedTerm,weighted+weightedTerm)) (1,0)

def packedCoefficients (width : ℕ) : ℕ → Array ℤ × Array ℤ
  | 0 => (#[0],#[0])
  | n+1 =>
    let (connected,weighted) := packedCoefficients width n
    let (c,w) := packedTerms connected width (n+1)
    (connected.push c,weighted.push w)

def packedReciprocal (width bits : ℕ) : ℕ → ℕ → ℕ → ℤ
  | _, _, 0 => 0
  | 0, start, _+1 => (1 <<< bits) / (start : ℤ)
  | h+1, start, count+1 =>
    let l := min (2^h) (count+1)
    let r := count+1-l
    (packedReciprocal width bits h start l <<< (width*r)) +
      packedReciprocal width bits h (start+l) r
termination_by h _ _ => h

def packedCoefficient (width degree : ℕ) (value : ℤ) : ℤ :=
  let shift := width*degree
  let round : ℤ := if shift = 0 then 0 else 1 <<< (shift-1)
  let quotient := (value+round) >>> shift
  let half : ℤ := 1 <<< (width-1)
  (quotient+half) % (2*half)-half

def packedBounds (through : ℕ) : Array (ℤ × ℤ) :=
  let bits := 10*through+80
  let width := 2*bits+4
  let maxDegree := Nat.fast_choose through 2
  let reciprocal := packedReciprocal width bits (maxDegree.log2+1) 1 maxDegree
  let (_,weighted) := packedCoefficients width through
  Array.ofFn fun size : Fin (through+1) =>
    let n := size.val
    let degree := Nat.fast_choose n 2
    let r := reciprocal >>> (width*(maxDegree-degree))
    let e : ℤ := 1 <<< bits
    let digit := packedCoefficient width degree (weighted[n]!*r)
    let err : ℤ := 1 <<< (10*n)
    (((e+digit-err) <<< (50 : ℕ))/e, ((e+digit+err) <<< (50 : ℕ))/e + 1)

def packedChecks (through : ℕ) (bounds : Array (ℤ × ℤ)) : Bool :=
  let sizes := List.finRange through
  (sizes.all fun i =>
    if 3 ≤ i.val then checkAdjacent (2^50) i.val bounds[i.val]! bounds[i.val+1]! else true) &&
  (sizes.all fun i =>
    if 4 ≤ i.val then checkDisjoint (2^50) i.val bounds[i.val]! bounds[i.val+1]! else true)

def main (args : List String) : IO Unit := do
  let some through := args.head?.bind String.toNat? | throw (IO.userError "Supply the final graph size")
  let bounds := packedBounds through
  unless packedChecks through bounds do
    throw (IO.userError "Packed interval comparison failed")
  IO.println s!"{through}: {bounds[through]!}"

end GuptaComponentIntegral

def main := GuptaComponentIntegral.main
