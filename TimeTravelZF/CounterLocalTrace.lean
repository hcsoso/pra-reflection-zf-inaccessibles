import TimeTravelZF.CounterReindex

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

namespace Script.Counter
open Script.Scan TreeScan
variable {n : Nat} {Δ : List (Formula n)} {p a l t x y s d : Term n}

namespace Evaluation
open TreeScan.Travel.Inputs
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger.Seal.Back.Uniform
variable {g b q w : Term n} {xs : List (Term n)} {P Q : Formula n}

open Template
variable {ρ : Rename.Slots n} {Γ Ω : List Pattern} {A : Pattern}

namespace Graph
open Extension
variable {B : Pattern} {m i j : Nat}


namespace Reindex
variable {σ τ : Nat → Nat} {k : Nat}

open Graph.Trace
variable {X Y Z y v : Nat}

def triple (X y Z : Nat) := ZF.push Z (ZF.push y (fun _ => X))

theorem tripleFits (hx : X < m) (hy : y < m) (hz : Z < m) :
    Fits (triple X y Z) 3 m := by
  intro i _
  match i with
  | 0 => exact hz
  | 1 => exact hy
  | _+2 => exact hx

def zeroDown (mul : Bool) (hx : X < m) (hy : y < m) (hz : Z < m) :
    Derives m [loose mul X y Z, Extension.empty y, (start mul X Z).neg] := by
  have h := transport (looseZero mul) id _ (tripleFits hx hy hz)
  cases mul <;> exact h

def zeroUp (mul : Bool) (hx : X < m) (hy : y < m) (hz : Z < m) :
    Derives m [Extension.empty y,start mul X Z,(exactTrace mul X y Z).neg] := by
  have h := transport (Decode.exactZero mul) id _ (tripleFits hx hy hz)
  cases mul <;> exact h

def quadruple (X y Y Z : Nat) := ZF.push Z (ZF.push Y (ZF.push y (fun _ => X)))

theorem quadFits (hx : X < m) (hy : y < m) (hY : Y < m) (hz : Z < m) :
    Fits (quadruple X y Y Z) 4 m := by
  intro i _
  match i with
  | 0 => exact hz
  | 1 => exact hY
  | 2 => exact hy
  | _+3 => exact hx

def stepDown (mul : Bool) (hx : X < m) (hy : y < m) (hY : Y < m) (hz : Z < m) :
    Derives m [loose mul X Y Z,successor y Y,(Graph.Trace.predecessor mul X y Z).neg] := by
  have h := transport (looseStep mul) id _ (quadFits hx hy hY hz)
  cases mul <;> exact h

def stepUp (mul : Bool) (hx : X < m) (hy : y < m) (hY : Y < m) (hz : Z < m) (hv : v < m) :
    Derives m [exactTrace mul X y v,successor y Y,operation mul X v Z,
      (exactTrace mul X Y Z).neg] := by
  have f : Fits (ZF.push v (quadruple X y Y Z)) 5 m := by
    intro i hi
    cases i with
    | zero => exact hv
    | succ i => exact quadFits hx hy hY hz i (Nat.lt_of_succ_lt_succ hi)
  have h := transport (Decode.Insert.exactStep mul) id _ f
  cases mul <;> exact h

def identify (slot : Nat) (hi : i < m) (hj : j < m) :
    Derives m [(Conflict.pair (Pattern.value slot)).neg,.value slot i,.value slot j,(Pattern.eq i j).neg] := by
  have f : Fits (ZF.push i (fun _ => j)) 2 m := by
    intro k _
    cases k
    · exact hi
    · exact hj
  exact transport (Conflict.conclude (u := 0) (v := 1) (m := 2) (by decide) (by decide))
    (fun _ => slot) _ f

end Reindex
end Graph

end Evaluation

end Script.Counter
end TimeTravelZF.Aux.Replay.Numeric.Internal
