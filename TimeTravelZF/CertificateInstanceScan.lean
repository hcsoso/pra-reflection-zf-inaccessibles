import TimeTravelZF.CertificateInstanceLift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.InstanceCode
open Program Stopping Coding PRLogic PRA Scan Scan.MP Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Inaccessible.Induction
open Indexed (W X fetch scan atKey evalScan)
open Target (choice choose previous previousL previousR cEq wrapEq pairEq)
variable {n : Nat} {Δ : List (Formula n)} {w x y : Term n}

open Inaccessible.Induction.Transfer TreeScan
open TreeScan.Library.Encode (val)

open Aux
open DenialCode (tagged taggedEq paired pairedEq tagCode pairCodeOf tagEq joinEq)
open Substitution (raised raisedSucc)
variable {m d k : Nat} {xs : List (Term n)}

def stepFor (p : P) : P :=
  let fields := paired (Target.numerals.apply₁ Target.l) (Target.numerals.apply₁ Target.r)
  let index := Target.numerals.apply₁ Target.raw
  let row := paired (p.apply₂ Target.l W) (Target.numerals.apply₁ Target.r)
  let nums := paired (p.apply₂ Target.l W) (p.apply₂ Target.r W)
  let child := fetch Target.raw W
  let both := paired (fetch Target.l W) (fetch Target.r W)
  let inner := fetch Target.raw (succ.apply₁ W)
  choose 0 (tagged 0 fields) (
    choose 1 (tagged 1 fields) (
    choose 2 (tagged 2 fields) (
    choose 3 (tagged 3 index) (
    choose 4 (tagged 4 index) (
    choose 5 (tagged 5 row) (
    choose 6 (tagged 6 nums) (
    choose 7 (tagged 7 nums) (
    choose 8 (tagged 8 child) (
    choose 9 (tagged 9 both) (
    choose 10 (tagged 10 child) (
    tagged 11 inner)))))))))))
def step := stepFor DenialCode.termP
def formulaP := scan step
def FCode (x d : Nat) := atKey step x d

theorem nodeFor (p : P) (j x d : Nat) :
    atKey (stepFor p) (node j x) d =
      let z := pairCodeOf (Target.N (unpair x).1) (Target.N (unpair x).2)
      let y := pairCodeOf (p.eval (two (unpair x).1 d)) (p.eval (two (unpair x).2 d))
      if j = 0 then tagCode 0 (z)
      else if j = 1 then tagCode 1 (z)
      else if j = 2 then tagCode 2 (z)
      else if j = 3 then tagCode 3 (Target.N x)
      else if j = 4 then tagCode 4 (Target.N x)
      else if j = 5 then tagCode 5 (pairCodeOf (p.eval (two (unpair x).1 d)) (Target.N (unpair x).2))
      else if j = 6 then tagCode 6 (y)
      else if j = 7 then tagCode 7 (y)
      else if j = 8 then tagCode 8 (atKey (stepFor p) x d)
      else if j = 9 then tagCode 9 (pairCodeOf (atKey (stepFor p) (unpair x).1 d) (atKey (stepFor p) (unpair x).2 d))
      else if j = 10 then tagCode 10 (atKey (stepFor p) x d)
      else tagCode 11 (atKey (stepFor p) x (d+1)) := by
  obtain ⟨a,b,rfl⟩ : ∃ a b, x = Coding.pair a b := ⟨_,_,(pair_unpair _).symm⟩
  have binder : (fetch Target.raw (succ.apply₁ W)).eval
      (Indexed.env (stepFor p) (node j (Coding.pair a b)) d) = atKey (stepFor p) (Coding.pair a b) (d+1) :=
    Indexed.lookup (Target.rawAt _ _ _ _) ((Symbol.succEval _ _).trans (congrArg Nat.succ (Indexed.width _ _ _)))
      (Indexed.deeper _ (right_lt_node _ _))
  rw [evalScan]
  change (choose 0 _ (choose 1 _ (choose 2 _ (choose 3 _ (choose 4 _ (choose 5 _ (choose 6 _ (choose 7 _ (choose 8 _ (choose 9 _ (choose 10 _ (_)))))))))))).eval (Indexed.env (stepFor p) _ _) = _
  simp only [choice,taggedEq,pairedEq,app₂,app₁,Target.rawAt,Target.leftAt,Target.rightAt,
    Indexed.width,previous,previousL,previousR,binder,unpair_pair,Target.N]

theorem nodeEq (j x d : Nat) :
    FCode (node j x) d =
      let z := pairCodeOf (Target.N (unpair x).1) (Target.N (unpair x).2)
      let y := pairCodeOf (DenialCode.T (unpair x).1 d) (DenialCode.T (unpair x).2 d)
      if j = 0 then tagCode 0 (z)
      else if j = 1 then tagCode 1 (z)
      else if j = 2 then tagCode 2 (z)
      else if j = 3 then tagCode 3 (Target.N x)
      else if j = 4 then tagCode 4 (Target.N x)
      else if j = 5 then tagCode 5 (pairCodeOf (DenialCode.T (unpair x).1 d) (Target.N (unpair x).2))
      else if j = 6 then tagCode 6 (y)
      else if j = 7 then tagCode 7 (y)
      else if j = 8 then tagCode 8 (FCode x d)
      else if j = 9 then tagCode 9 (pairCodeOf (FCode (unpair x).1 d) (FCode (unpair x).2 d))
      else if j = 10 then tagCode 10 (FCode x d)
      else tagCode 11 (FCode x (d+1)) := nodeFor DenialCode.termP j x d

end TimeTravelZF.Arithmetic.Certificate.InstanceCode