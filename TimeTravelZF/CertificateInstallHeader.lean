import TimeTravelZF.CertificateHeaderAgreement

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Slot (Ports formulaPeak)
open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 4000000

open Pattern (Slots extend)
open Template (HistoryRow)

def sameExpr (S : Slot 2) (σ τ : Fin m → Term 2)
    (eq : ∀ i, Proof hypotheses (.eq (σ i) (τ i))) (t : Term m) :
    Proof hypotheses (.eq (S.expr σ t) (S.expr τ t)) := by
  match t with
  | .var i => exact eq i
  | .app f xs =>
    exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _)
      (Slot.argsEq (xs := fun i => S.expr σ (xs i)) (ys := fun i => S.expr τ (xs i))
        (fun i => sameExpr S σ τ eq (xs i)))))

def sameExtend {σ τ : Slots 2 m}
    (eq : ∀ d i, Proof hypotheses (.eq (σ d i) (τ d i))) (d : Nat) (i : Fin (m+1)) :
    Proof hypotheses (.eq (extend σ d i) (extend τ d i)) := by
  cases i using Fin.cases with
  | zero => exact .refl _
  | succ i => exact eq (d+1) i

def sameForm (S : Slot 2) {m : Nat} (σ τ : Slots 2 m)
    (eq : ∀ d i, Proof hypotheses (.eq (σ d i) (τ d i))) (A : Formula m) :
    Proof hypotheses (.eq (S.form σ A) (S.form τ A)) := by
  match A with
  | .falsum => exact .refl _
  | .eq x y => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameExpr S _ _ (eq 0) x) (sameExpr S _ _ (eq 0) y))
  | .imp a b => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameForm S σ τ eq a) (sameForm S σ τ eq b))
  | .conj a b => exact mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
      (sameForm S σ τ eq a) (sameForm S σ τ eq b))
  | .all a => exact mapTwo .nodeCode (.refl _) (sameForm S _ _ (sameExtend eq) a)
  | .ex a => exact mapTwo .nodeCode (.refl _) (sameForm S _ _ (sameExtend eq) a)

def inputHeader := rehead k ((z.bind k P).priceChannel k (frameWidth k))

def installHeader {A : Formula 29} (r : z.conclusionAt k P A) :
    z.conclusionAt k P (A.subst (z.inputHeader k P)) := by
  let σ := Layout.slotsFor k z.input
  let S := z.frame k P
  have e := sameForm S σ (S.plug σ (z.inputHeader k P)) (z.headAgreement k P) A
  rw [S.plugForm] at e
  exact HistoryRow.cast r e

end TimeTravelZF.Arithmetic.Certificate.Uniform.Fields
