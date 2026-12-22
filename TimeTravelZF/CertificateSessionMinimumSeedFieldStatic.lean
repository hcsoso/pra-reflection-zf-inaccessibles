import TimeTravelZF.CertificateSessionMinimumSeedFieldWidth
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

structure Data (Δ : List (Formula n)) (m g r t : Term n) where
  ctx : Proof Δ (envOk (.unary .succ m) g)
  root : Proof Δ (expression (.unary .succ m) r)
  arg : Proof Δ (expression (.unary .succ m) t)

def Data.ok (h : Data Δ m g r t) (ha : Proof Δ (expression (.unary .succ m) a)) :
    ∀ i, Proof Δ (expression (.unary .succ m) (args r t a i)) :=
  Fin.cases h.root (Fin.cases h.arg (Fin.cases ha (fun j => Fin.elim0 j)))

def tagMove (j : Nat) (e : Proof Δ (.eq x (tag j a))) :
    Proof Δ (.eq x (standardTag j a)) := e.eqTrans (binMove _ (SeedDenotation.numeralEq j) (.refl _))

def negLaw : Proof (n := 3) [] (.imp (safe (.var 0) (.var 1) (.var 2))
    (safe (.var 0) (.var 1) (tagTerm 8 (.var 2)))) :=
  .impIntro (negative (.logical (.premise .zero)))

def exLaw : Proof (n := 3) [] (.imp (safe (.var 0) (.var 1) (.var 2))
    (safe (.var 0) (.var 1) (tagTerm 11 (.var 2)))) :=
  .impIntro (binder (.logical (.premise .zero)))

def bothLaw : Proof (n := 4) [] (.imp (safe (.var 0) (.var 1) (.var 2))
    (.imp (safe (.var 0) (.var 1) (.var 3)) (safe (.var 0) (.var 1) (joinCode 9 (.var 2) (.var 3))))) :=
  .impIntro (.impIntro (both (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def goal (r t d x : Term n) := tested r t (translated x d)


end TimeTravelZF.Arithmetic.Certificate.SeedDenotation.FieldWidth
