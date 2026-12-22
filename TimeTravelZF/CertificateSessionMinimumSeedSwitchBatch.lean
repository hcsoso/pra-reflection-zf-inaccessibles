import TimeTravelZF.CertificateSessionMinimumSeedSwitchRun

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {a t u v j table : Term n}
set_option maxHeartbeats 520000

namespace Session
variable {D : Session}

namespace PhysicalLaunch
variable {d : Nat}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (fires combine evaluateGate off toGate quiet)
set_option maxRecDepth 8192
set_option pp.maxSteps 150


open ScanTable.FixedLookup.NumberGate (args)


open ScanTable.FixedLookup
namespace Switch




namespace Mount
open Arithmetic.Certificate
open Uniform.Fields.SeedScanner
open Scan Assembly
open Slot (compiled peak)
open Pattern (Slots substNum substCons substExpr substArgs)
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (HistoryRow)
open HistoryInduction (Language)
open MinimumFold.Pack
open MinimumFold.Pack.ContextCode (Loop shrink Batch)
open Uniform (hypotheses)
open PathFold.Packed
open Inaccessible.Induction.Transfer
variable {L : Language} {Γ : List (Formula 2)} {w q m e : Term 2}
variable (U : Slot 3) (space : Visible.width ≤ U.arity) (r : Engines) (k : Nat) (u : Term 2)
open MinimumFold.Pack.ContextCode.Vary (inputs guarded)
set_option maxHeartbeats 350000

open Template.Standard (Admissible)
open MinimumFold.Pack.ContextCode (source)
open MinimumFold.Pack.ContextCode.Vary (premises)
variable (σ : Slots 2 n) (w₀ : Term 2) (g : Term 3) (c : Call n)

open MinimumFold.Pack.ContextCode (expand substituted)
open MinimumFold.Pack.ContextCode.Vary (instantiate resolve stackSub matchSlot align)
variable {A : Formula n}

def checkRow (U : Slot 3) (v : Admissible hypotheses σ w₀) (xs : Term 2)
    (row : HistoryRow L (premises (g.subst inputs) w₀) (w₀.subst shrink)
      ((guarded U).language.stack (feed σ) (g.subst inputs) Δ)
      ((guarded U).form (feed σ) A))
    (ok : (Rename.slot (MinimumFold.Pack.bind xs) U).Good hypotheses)
    (ctx : Proof hypotheses (envOk w₀ (g.subst (MinimumFold.Pack.bind xs)))) :
    let S := Rename.slot (MinimumFold.Pack.bind xs) U
    Proof hypotheses ((rules L).ok (row.code.subst (ContextCode.expand xs)) w₀
      (S.language.stack σ (g.subst (MinimumFold.Pack.bind xs)) Δ) (S.form σ A)) := by
  let τ := feed σ
  have p := ContextCode.Vary.instantiate (c := (guarded U).language.stack τ (g.subst inputs) Δ)
    (a := (guarded U).form τ A) (t := Scan.read (rules L).scanner row.code)
    ctx (ContextCode.Vary.resolve g xs) row.check
  rw [Scan.read,Term.subst_unary,stackSub,Rename.subForm] at p
  let h := matchSlot U xs ok
  exact p.eqTrans (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
    (h.context _ _ (ContextCode.Vary.align v xs) (ContextCode.Vary.resolve g xs) Δ) (h.formulas _ _ (ContextCode.Vary.align v xs) A)))

def batch (v : Admissible hypotheses σ w₀) (cap : peak (Specialize.extra k) < U.arity)
    (leaf : leaves U space r k u σ w₀ g c (Δ := Δ) L)
    {F : Term 2 → Slot 2} {G : Term 2 → Term 2}
    (hf : ∀ x, Rename.slot (MinimumFold.Pack.bind x) U = F x)
    (hg : ∀ x, g.subst (MinimumFold.Pack.bind x) = G x)
    (ok : ∀ x, (F x).Good hypotheses) (ctx : ∀ x, Proof hypotheses (envOk w₀ (G x))) :
    let T := fun x => frame space r k u (F x)
    Batch L w₀ (ProofPort.stack T σ G Δ)
      (ProofPort.statement T σ (c.rejects (key space k) (reply space))) := by
  let row := run U space r k u σ w₀ g c v cap leaf
  refine ⟨_,substituted Expressible.variableArg row.code,fun x => ?_⟩
  let V := template space r k u U
  have a : Rename.slot (MinimumFold.Pack.bind x) V = frame space r k u (F x) := by
    rw [show V = template space r k u U from rfl,specialize,hf]
  have check := checkRow σ w₀ g V v x row
    (by rw [a]; exact good space r k u (ok x)) (by rw [hg]; exact ctx x)
  dsimp only at check
  rw [a,hg] at check
  exact check

end Mount

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
