import TimeTravelZF.CertificateSessionMinimumSeedSwitchWire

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

def need (w g : Term 2) :=
  Formula.conj (source.subst shrink) (envOk (w.subst shrink) g)

def feed :=
  direct (fun j => (σ 0 j).subst shrink)

def data : Visible.Source :=
  let S := bank U space r k u
  let a := g.subst inputs
  ⟨need w₀ a,w₀.subst shrink,S.language.stack (feed σ) a Δ,
    shrink 0,shrink 1,(readerAt r k u).subst shrink,Visible.values S (feed σ) c⟩

def enough (w g : Term 2) : Proof (premises g w) (need w g) :=
  .conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))

def feedOk (a : Term 2) (v : Admissible hypotheses σ w₀) :
    Admissible [need w₀ a] (feed σ) (w₀.subst shrink) := by
  apply directValid
  intro j
  have h := Specialize.closed (Δ := [need w₀ a]) shrink
    (show Proof [] (.imp source (expression w₀ (σ 0 j))) from .impIntro (v.valid 0 j))
  have t := Proof.impElim h (.conjLeft (.logical (.premise .zero)))
  simp only [expression,Formula.subst,Term.subst_binary,Term.subst_one] at t
  exact t

def ready (v : Admissible hypotheses σ w₀) :
    let B := data U space r k u σ w₀ g c (Δ := Δ)
    Visible.Ready [B.need] B.w B.g B.reader B.inputs := by
  let T := bank U space r k u
  let a := g.subst inputs
  have ok : T.Good [need w₀ a] := ContextCode.Vary.good _
  have valid := feedOk σ w₀ a v
  have ctx : Proof [need w₀ a] (envOk (w₀.subst shrink) a) :=
    .conjRight (.logical (.premise .zero))
  have stackOk := (T.scope ok).env (m := n) (e := (show T.language.E n from feed σ))
    (w := w₀.subst shrink) (show (T.scope ok).Valid (m := n) (feed σ) (w₀.subst shrink) from valid) ctx Δ
  exact Visible.fromCall (slot := T) (feed σ) c ok valid stackOk (shrinkOk (readerOk r k u))

def leaves (L : Language) :=
  (data U space r k u σ w₀ g c (Δ := Δ)).leaves r L

def run (v : Admissible hypotheses σ w₀) (cap : peak (Specialize.extra k) < U.arity)
    (leaf : leaves U space r k u σ w₀ g c (Δ := Δ) L) :
    let T := bank U space r k u
    HistoryRow L (premises (g.subst inputs) w₀) (w₀.subst shrink)
      (T.language.stack (feed σ) (g.subst inputs) Δ)
      (T.form (feed σ) (c.rejects (key space k) (reply space))) := by
  let B := data U space r k u σ w₀ g c (Δ := Δ)
  let T := bank U space r k u
  have qf : QuantifierFree B.need := .conj (Specialize.free _ (.eq _ _)) (.eq _ _)
  let h := B.assemble space r (Specialize.extra k) qf
    (ready U space r k u σ w₀ g c (Δ := Δ) v) leaf (enough w₀ (g.subst inputs))
  exact h.cast (Visible.asStage (Visible.capacity.fits T (Nat.max_le.mp space).1)
    (feed σ) c (scanCode U space r k u) (.fixed _ cap)
    (menuCode U space r k u) (replyCode U space r k u))

end Mount

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
