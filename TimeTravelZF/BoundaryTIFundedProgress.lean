import TimeTravelZF.BoundaryTIFundedOpening
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Transfer.Funded
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
open Deduction.Permanent
open Deduction.Permanent.Merge.Reserve.History
open Generate Generate.Command Generate.Command.Launch
open Travel.Funding (depth demand required)
open NumericBridge (Tower.grade)
variable {n k m : Nat} {Δ : List (Formula n)} {A : Signed.Formula}
open Annotated (source goal)
open HistoryInduction (progressive)
variable {P : Formula (n+2)} {b : Term n}

def cases {U V R : Formula n} (h : HistoryInduction.Proof (language k) Δ (.imp U.neg V))
    (left : HistoryInduction.Proof (language k) (U :: Δ) R)
    (right : HistoryInduction.Proof (language k) (V :: Δ) R) :
    HistoryInduction.Proof (language k) Δ R := by
  have law : PRA.Proof Δ (.imp (.imp U R) (.imp (.imp V R) (.imp (.imp U.neg V) R))) := by
    refine .impIntro (.impIntro (.impIntro (.impElim (.peirce (B := .falsum)) (.impIntro ?_))))
    refine .impElim (.logical (.premise (.succ (.succ .zero))))
      (.impElim (.logical (.premise (.succ .zero))) (.impIntro ?_))
    exact .impElim (.logical (.premise (.succ .zero)))
      (.impElim (.logical (.premise (.succ (.succ (.succ (.succ .zero)))))) (.logical (.premise .zero)))
  exact .mp (.mp (.mp (.arithmetic law) (.impIntro left)) (.impIntro right)) h

def progress
    (first : HistoryInduction.Proof (language k)
      (atStart k (.var 1) :: source k b (annotate k P) Δ) (goal k b (annotate k P)))
    (later : HistoryInduction.Proof (language k)
      (P :: source k b (annotate k P) Δ) (goal k b (annotate k P))) :
    HistoryInduction.Proof (language k) Δ (progressive (language k) (Annotated.family b (annotate k P))) :=
  Annotated.advance (cases (.arithmetic (.logical (.premise .zero))) first later)

def reflect (k : Nat) (driver : Program 3) (A : Signed.Formula) (ok : A.arity ≤ m)
    (P : Formula (m+3))
    (first : HistoryInduction.Proof (language k)
      (atStart k (.var 1) :: source k (budget k A ok) (annotate k P) [launched k driver A ok])
      (goal k (budget k A ok) (annotate k P)))
    (later : HistoryInduction.Proof (language k)
      (P :: source k (budget k A ok) (annotate k P) [launched k driver A ok])
      (goal k (budget k A ok) (annotate k P))) :
    HistoryInduction.Proof (language k) [] (Theory.reflection k m A) := by
  let Γ := [(NumberTerms.formula (Reflection.variables m) A).neg,Theory.premise k m A]
  have launch := start (Γ := Γ) k driver A ok
    (Volume.startAt k A ok (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))
  exact HistoryInduction.Proof.close (.allIntro
    (HistoryInduction.reflect (language k) (Annotated.family (budget k A ok) (annotate k P))
      (opening k _ P) (Denial.discharge (progress first later) launch)))

end TimeTravelZF.Inaccessible.Induction.Transfer.Funded
