import Std

/-!
finite spatial windows for the parity waves. a tile of the window at
offset (column - 1, row - 1) stores A + 2 F + 4 G, with G = F(t+1).
digit bits 0,1,2 are the low horizontal, vertical and time digits.
every comparison below is of sorted sets of actual states, never hashes.
-/
namespace OneBit.Closure

def digits : List Nat := List.range 8

def unique (l : List Nat) : List Nat :=
  (Std.HashSet.ofList l).toList.mergeSort

def start : Nat := (List.range 16).foldl (fun w _ => w * 8 + 4) 0

def get (w index : Nat) : Nat := (w >>> (3 * index)) &&& 7

/-- x,y are fine offsets plus the spatial digits, biased by 2.
the quotient is the parent array index (the coarse bias is 1). -/
def refineAt (w x y e : Nat) : Nat :=
  let k := 4 * (y / 2) + x / 2
  if x % 2 != y % 2 then 0
  else if x % 2 == 0 then
    let u := get w k
    let f := (u >>> 1) &&& 1
    let g := u >>> 2
    if e == 0 then f + 4 * (f ^^^ g) else g + 2 * (f ^^^ g)
  else
    let u := get w k ^^^ get w (k+1) ^^^ get w (k+4) ^^^ get w (k+5)
    if e == 0 then u &&& 3 else u &&& 5

def expand (w d width : Nat) : Nat :=
  let x := 2 - width / 2 + d % 2
  let y := 2 - width / 2 + d / 2 % 2
  let side := width + 2
  (List.range (side * side)).foldl (fun acc k =>
    acc ||| (refineAt w (x + k % side) (y + k / side) (d / 4) <<< (3*k))) 0

/-- the 4x4 final readout uses a 6x6 window. -/
def readFour (w d : Nat) : Nat :=
  let u := expand w d 4
  let i := 1 ^^^ (d % 2) ^^^ (d / 4)
  let j := 1 ^^^ (d / 2 % 2) ^^^ (d / 4)
  let offset := 6*j + i
  (List.range 16).foldl (fun acc k =>
    let origin := 6 * (k / 4) + k % 4
    let bit := [0, 1, 6, 7].foldl (fun z c =>
      let a := get u (origin + c + offset)
      let b := get u (origin + c + (7 - offset))
      z ^^^ ((a ^^^ b ^^^ (b >>> 1)) &&& 1)) 0
    2 * acc + bit) 0

/-- each window has one entry per applicable tag. 0 = distant,
1 = exterior, 2..5 = constant spatial prefix, retaining its digit. -/
def base : List Nat := unique (digits.flatMap fun a =>
  digits.flatMap fun b =>
    let w := expand (expand start a 2) b 2
    if a % 4 == b % 4 then [8*w + 2 + a % 4] else [8*w, 8*w + 1])

def extend (z d : Nat) : Nat :=
  let tag := z % 8
  let tag' := if tag ≤ 1 ∨ tag = 2 + d % 4 then tag else 1
  8 * expand (z / 8) d 2 + tag'

def step (l : List Nat) : List Nat :=
  unique (l.flatMap fun z => digits.map (extend z))

/-- n = 0 means side 4. -/
def levels : Nat → List Nat
  | 0 => base
  | n+1 => step (levels n)

def select (tag : Nat) (l : List Nat) : List Nat :=
  (l.filter (fun z => z % 8 == tag)).map (· / 8)

/-- n = 0 means side 8 after the final expansion. -/
def effects (n tag : Nat) : List Nat :=
  unique ((select tag (levels n)).flatMap fun w => digits.map (readFour w))

def allWindows (n : Nat) := unique ((levels n).map (· / 8))

/-- the auxiliary calculation keeps first-three horizontal bits 011 or 100. -/
def auxiliary (horizontal : List Nat) : List Nat :=
  horizontal.foldl (fun l b =>
    unique (l.flatMap fun w =>
      (digits.filter (fun d => d % 2 == b)).map (fun d => expand w d 2))) [start]

def origin : Nat → List Nat
  | 0 => [start]
  | n+1 => unique ((origin n).flatMap fun w => [expand w 0 2, expand w 4 2])

def shifted : Nat → List Nat
  | 0 => unique (auxiliary [0,1,1] ++ auxiliary [1,0,0])
  | n+1 => unique ((shifted n).flatMap fun w => digits.map fun d => expand w d 2)

/-- restriction to columns -1,0 and rows -1,0,1. -/
def restrictSix (w : Nat) : Nat := w &&& (63 + 63 * 4096 + 63 * 4096 * 4096)

def missing (n : Nat) : List Nat :=
  let shifts := (shifted n).map restrictSix
  (unique ((origin (n+3)).map restrictSix)).filter (fun w => !(shifts.contains w))

end OneBit.Closure
