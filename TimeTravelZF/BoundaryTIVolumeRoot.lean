import TimeTravelZF.BoundaryTIVolumeNumeric
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Volume
open Arithmetic Arithmetic.Program PRLogic PRA
open Aux Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan Lowering
open TreeScan.Library (Site Reach paths descend follow followEq)
open TreeScan.Library.Encode (code val)
variable {n : Nat} {Δ : List (Formula n)} {x g l r : Term n} {R : Formula n}

open TreeScan.Travel.Agreement Arithmetic.Stopping
variable {m : Nat} {A : Signed.Formula}

def controller (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :=
  shared (Matrix.book A ok) (scannerFor k A ok)

def checkedSeed (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) : Formula (m+1) :=
  let xs := Reflection.variables m
  Formula.conj (Transfer.checked (controller k A ok) .zero
      (.app (Specialize.rootProgram k A ok) Term.var) (Specialize.context k A xs))
    (Stored.valid (Stored.fact A) (Specialize.initial xs))

def startAt (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) {Γ : List (Formula (m+1))}
    (prem : Proof Γ (Theory.premise k m A))
    (no : Proof Γ (NumberTerms.formula (Reflection.variables m) A).neg) :
    Proof Γ (checkedSeed k A ok) := by
  have a := Specialize.rootAt k A ok prem
  exact .conjIntro (.conjIntro (admit (Matrix.book A ok) (.conjLeft a)) (.conjRight a))
    (Stored.add (Answers.start (Specialize.arity A ok) no) (Stored.empty _))

def startInPRA (k : Nat) (A : Signed.Formula) (ok : A.arity ≤ m) :
    Proof [] (Formula.close (m+1)
      (.imp (Theory.premise k m A)
        (.imp (NumberTerms.formula (Reflection.variables m) A).neg (checkedSeed k A ok)))) :=
  Proof.close (.impIntro (.impIntro (startAt k A ok (.logical (.premise (.succ .zero)))
    (.logical (.premise .zero)))))

def reflect {k : Nat} (ok : A.arity ≤ m)
    (b : Term (m+1)) (P : Formula (m+3)) (z : Term (m+1))
    (initial : HistoryInduction.Proof (language k) [checkedSeed k A ok]
      (P.subst (Annotated.put z (Annotated.put (Deduction.Permanent.tape k .zero) Term.var))))
    (step : HistoryInduction.Proof (language k)
      (Annotated.source k b P [checkedSeed k A ok]) (Annotated.goal k b P)) :
    HistoryInduction.Proof (language k) [] (Theory.reflection k m A) := by
  let Γ := [(NumberTerms.formula (Reflection.variables m) A).neg,Theory.premise k m A]
  have seed := startAt (Γ := Γ) k A ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero))
  exact HistoryInduction.Proof.close (.allIntro
    (HistoryInduction.reflect (language k) (Annotated.family b P)
      (Denial.discharge (Annotated.opening k b P z initial) seed)
      (Denial.discharge (Annotated.advance step) seed)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Volume
