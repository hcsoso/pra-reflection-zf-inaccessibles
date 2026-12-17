import TimeTravelZF.TupleReflection
import TimeTravelZF.PiOne
import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealBackZF

set_option autoImplicit false

namespace TimeTravelZF.Arithmetic.PiOne
open PRLogic Stopping PRA

/-- The free slots, starting at zero, are the counterexample, the proof
code and all parameters. Only the parameters enter the numeral tuple. -/
def failureAt (k : Nat) (δ : Signed.Formula) : Formula (k+2) :=
  (NumberTerms.formula (NumberTerms.under (Reflection.variables k)) δ).neg

def TupleCertificate (d : Data) (k : Nat) (δ : Signed.Formula) (badCode : Term (k+2)) :=
  Proof [failureAt k δ, (Reflection.premiseAt k (universal δ)).weaken] (d.passes badCode)

private def consistent (d : Data) (k : Nat) : Formula k :=
  .all (d.passes (.var 0)).neg

private theorem liftCon (d : Data) (k : Nat) :
    (consistent d k).weaken = consistent d (k+1) := by
  simp only [consistent, Data.passes, Formula.neg, Formula.weaken, Formula.rename,
    Term.rename_unary, Term.rename_one, Term.rename, Fin.cases_zero]

private def bindParams (d : Data) (k : Nat) (A : Formula k)
    (h : Proof [consistent d k] A) : Proof [d.consistency] (Formula.close k A) := by
  induction k with
  | zero => exact h
  | succ k ih =>
    refine ih (.all A) (.allIntro ?_)
    simpa only [List.map_cons, List.map_nil, liftCon] using h

private def rejectAt {d : Data} {k : Nat} {Δ : List (Formula k)} (t : Term k)
    (pos : Position Δ (consistent d k)) : Proof Δ (d.passes t).neg := by
  have h : Proof Δ (.all (d.passes (.var 0)).neg) := .logical (.premise pos)
  simpa only [Data.passes, Formula.instantiate, Formula.neg, Formula.subst,
    Term.subst_unary, Term.subst_one, Term.subst, Fin.cases_zero] using Proof.allElim t h

/-- No parameter is specialized externally. The proof binds the proof
variable before binding each of the k free number parameters. -/
def tupleFromConsistency {d : Data} {k : Nat} {δ : Signed.Formula} {t : Term (k+2)}
    (cert : TupleCertificate d k δ t) :
    Proof [] (.imp d.consistency (Reflection.instanceAt k (universal δ))) := by
  refine .impIntro (bindParams d k (Reflection.matrixAt k (universal δ)) (.allIntro ?_))
  simp only [List.map_cons, List.map_nil, liftCon]
  let A := Reflection.premiseAt k (universal δ)
  let B := failureAt k δ
  show Proof [consistent d (k+1)] (.imp A (.imp (.ex B) .falsum))
  refine .impIntro (.impIntro (.exElim (.logical (.premise .zero)) ?_))
  simp only [List.map_cons, List.map_nil, liftCon]
  exact .impElim (rejectAt (d := d) t (.succ (.succ (.succ .zero))))
    (embed cert (.keep _ (.skip _ (.keep _ (.skip _ .empty)))))

end TimeTravelZF.Arithmetic.PiOne

namespace TimeTravelZF.ZFReduction
open Arithmetic Arithmetic.PRLogic Arithmetic.Stopping

noncomputable def reflectTuple {k : Nat} {δ : Signed.Formula} {t : Term (k+2)}
    (cert : PiOne.TupleCertificate replayData k δ t) :
    WithStop (onHistories boardMoves.legal) (Reflection.instanceAt k (PiOne.universal δ)) :=
  .mp (.pra (PiOne.tupleFromConsistency cert)) consistency

end TimeTravelZF.ZFReduction
