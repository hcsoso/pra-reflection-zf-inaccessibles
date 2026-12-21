import TimeTravelZF.CertificateDestinationWitness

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

def projected (v : ∀ i, Proof Ξ (expression w₂ (u₂ i))) (ctx : Proof Ξ (envOk w₂ g₂))
    (i : Fin 29) (lt : i.val < 20) :
    Row Ξ w₂ g₂ (equals (u₂ i) (Pattern.expr u₂ (packedRead i))) :=
  Standard.applyFixed (directValid v) (fromEnv ctx) (project i lt)

def expandedOk (v : ∀ i, Proof Δ (expression w (u i))) {p c₀ tab : Term n}
    (ht : Proof Δ (expression w t)) (hp : Proof Δ (expression w p))
    (hc : Proof Δ (expression w c₀)) (hb : Proof Δ (expression w tab)) :
    ∀ i, Proof Δ (expression w (expanded k t p c₀ tab u i)) :=
  fun i => Pattern.exprProof (packageSlots t p c₀ tab u)
    (frontOk (witnessOk v) (frontOk ht (frontOk hp (frontOk hc
      (frontOk hb (fun i => Fin.elim0 i)))))) (Layout.pattern k i)

def repack (A : Family Ξ 29) (ctx : Proof Ξ (envOk w₂ g₂))
    (v : ∀ i, Proof Ξ (expression w₂ (u₂ i))) {t₂ p c₀ tab : Term 2}
    (ht : Proof Ξ (expression w₂ t₂)) (hp : Proof Ξ (expression w₂ p))
    (hc : Proof Ξ (expression w₂ c₀)) (hb : Proof Ξ (expression w₂ tab))
    (same : ∀ i : Fin 29, 20 ≤ i.val → u₂ i = expanded k t₂ p c₀ tab u₂ i)
    (h : HistoryRow L Ξ w₂ g₂ (A.atArgs u₂)) :
    HistoryRow L Ξ w₂ g₂ (A.atArgs (expanded k t₂ p c₀ tab u₂)) := by
  refine A.rewriteArguments ctx v (expandedOk v ht hp hc hb) ?_ h
  intro i
  by_cases lt : i.val < 20
  · rw [expandFirst k _ _ _ _ _ i lt]
    exact (projected v ctx i lt).history L
  · have r : Row Ξ w₂ g₂ (equals (u₂ i) (u₂ i)) := ⟨_,reflRow ctx (v i)⟩
    rw [← same i (by omega)]
    exact r.history L

end Destination
end TimeTravelZF.Arithmetic.Certificate.Template.Bundle