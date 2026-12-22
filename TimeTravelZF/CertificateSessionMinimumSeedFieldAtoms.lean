import TimeTravelZF.CertificateSessionMinimumSeedFieldStatic
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Script.Scan TreeScan Lowering
open TreeScan.Travel.Agreement.ObjectWalk (DiagonalRead.accepts)
open Template (Row pairMove)
open ClaimCode.Path (fromEnv)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n : Nat} {Δ : List (Formula n)} {a b c e x y u v d r s t f g w m : Term n}
set_option maxHeartbeats 1100000

open Translation (split)
open Bounds (inTerm inAtom inForm)
open Descent (room)
open TermLink (standardTag binMove)
open SeedDescent.DepthFold (Check Blueprint Contract)

set_option pp.maxSteps 90
set_option maxHeartbeats 240000
def compressed {i : Nat} (h : Row Δ w g (tested r t (standardTag i a)))
    (p : Proof Δ (.eq x (tag i a))) : Row Δ w g (tested r t x) :=
  Row.cast h (move (tagMove i p).symmEq _ _)

theorem closedNum (σ : Fin 3 → Term n) (j : Nat) :
    Pattern.expr σ (.numeral j) =
      Pattern.expr (fun i => cons .zero (.numeral i.val)) (Term.numeral (n := 0) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change appCode _ _ (cons (Pattern.expr σ (.numeral j)) .zero) =
      appCode _ _ (cons (Pattern.expr _ (Term.numeral (n := 0) j)) .zero)
    rw [ih]

def fixedExpr (u : Term 3) (h : Data Δ m g r t) (ha : Proof Δ (expression (.unary .succ m) a))
    (law : Proof (n := 3) [] (safe (.var 0) (.var 1) (.binary .nodeCode u (.var 2)))) :
    Row Δ (.unary .succ m) g (tested r t (Translation.bin (program .nodeCode)
      (Pattern.expr (direct (args r t a) 0) u) a)) :=
  Template.Standard.applyFixed (directValid (h.ok ha)) (fromEnv h.ctx) law

def fixedTag (j : Nat) (h : Data Δ m g r t) (ha : Proof Δ (expression (.unary .succ m) a))
    (law : Proof (n := 3) [] (safe (.var 0) (.var 1) (tagTerm j (.var 2)))) :
    Row Δ (.unary .succ m) g (tested r t (standardTag j a)) :=
  by
    have p := fixedExpr (.numeral j) h ha law
    rw [closedNum] at p
    exact p

def atomStep (j : Nat) (lo : 5 < j) (hi : j < 8) (h : Data Δ m g r t)
    (ha : Proof Δ (expression (.unary .succ m) a)) (e : Proof Δ (.eq x (tag j a))) :
    Row Δ (.unary .succ m) g (tested r t x) :=
  compressed (fixedTag j h ha (atom j lo hi _ _ _)) e

end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
