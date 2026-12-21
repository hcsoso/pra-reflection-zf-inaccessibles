import TimeTravelZF.CertificateDestinationShift

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Template.Bundle
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open Parameter (Slot)
open Pattern (Slots extend)
open Standard (Admissible Stable)
open ClaimCode.Path.ArithmeticRead (direct directValid)
variable {n m j : Nat} {Δ : List (Formula n)} {w g : Term n}
variable {σ τ : Slots n m} {xs ys : Fin m → Term n}
set_option maxHeartbeats 1800000

open Walk (Action)
open Maximal (existsCode)
open Alignment (EqualAt)
open ClaimCode.Path.ArithmeticRead.Logic.Machine.Eigen (up freshOk)
open Recover (fresh)
variable {r : Action n} {c : Nat} {t a : Term n} {L : HistoryInduction.Language}


namespace Destination
open Inaccessible.Induction
open ClaimCode.Operand.Closure.Archive.Descent.Redirect (combined)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.ArithmeticSeed.NumericalReply.Physical (body bodyAt)
open SourceProgram.Checked (Head.property)
variable {k : Nat} {u : Fin 29 → Term n}

open ClaimCode.Path (fromEnv)
variable {Ξ : List (Formula 2)} {u₂ : Fin 29 → Term 2} {w₂ g₂ : Term 2}

def repackHeader (A : Family Ξ 29) (ctx : Proof Ξ (envOk w₂ g₂))
    (v : ∀ i, Proof Ξ (expression w₂ (u₂ i))) {q : Fin 4 → Term 2}
    (hv : ∀ i, Proof Ξ (expression w₂ (q i))) (same : headerOk Ξ k q u₂)
    (h : HistoryRow L Ξ w₂ g₂ (A.atArgs u₂)) :
    HistoryRow L Ξ w₂ g₂ (A.atArgs (expanded k (u₂ 28) (q 1) (q 2) (q 3) u₂)) := by
  refine A.rewriteArguments ctx v (expandedOk v (v 28) (hv 1) (hv 2) (hv 3)) ?_ h
  intro i
  by_cases lt : i.val < 20
  · rw [expandFirst k _ _ _ _ _ i lt]
    exact (projected v ctx i lt).history L
  · have hi : 20 ≤ i.val := by omega
    let r : Row Ξ w₂ g₂ (equals (u₂ i) (u₂ i)) := ⟨_,reflRow ctx (v i)⟩
    have e := same i hi
    rw [exteriorAt k _ _ _ _ u₂ i hi] at e
    exact (r.cast (pairMove 1 (.refl _) e)).history L

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle