import TimeTravelZF.CertificateSessionHistoryStartStock
import TimeTravelZF.CertificateSessionMinimumContextFamily

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Arithmetic.Certificate
open ScannerCode (fixedP)
open Pattern (eval numeralEval)
open Slot (Ports)
open History.Generate
variable {n : Nat} {slot : Slot 2} {Δ : List (Formula n)}
set_option maxHeartbeats 360000

namespace Session
namespace PhysicalLaunch

open Template (HistoryRow Ambient)
open Template.Standard (Admissible)
open Pattern (Slots)
open Uniform.Fields.LaunchLog (reads)
open Pattern.Standard (sat sound add)
variable {Ξ : List (Formula 2)} {S : Slot 2} {ρ : Fin 2 → Nat}
variable {w : Term 2} {τ : Slots 2 n} {G : Ambient Ξ w}
variable {f r : Program 3} {L : HistoryInduction.Language}

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.Numeric
open ScanTable.FixedLookup.NumberGate (off)
open Uniform.Fields.LaunchLog (combine)
set_option maxRecDepth 8192
set_option pp.maxSteps 130


open MinimumFold.Pack (Expressible Frame)
open MinimumFold.Pack.ContextCode (Batch)
open Uniform (hypotheses)
namespace ProofPort
variable {F : Term 2 → Slot 2} {g : Term 2 → Term 2} {A : Formula n}

structure Stack (F : Term 2 → Slot 2) (τ : Slots 2 n) (w : Term 2) (g : Term 2 → Term 2) : Type where
  frame : Frame F
  expr : Expressible g
  good : ∀ xs, (F xs).Good hypotheses
  valid : Admissible hypotheses τ w
  ctx : ∀ xs, Proof hypotheses (Assembly.envOk w (g xs))

def statement (F : Term 2 → Slot 2) (τ : Slots 2 n) (A : Formula n) (xs : Term 2) :=
  (F xs).form τ A

def stack (F : Term 2 → Slot 2) (τ : Slots 2 n) (g : Term 2 → Term 2) (Δ : List (Formula n))
    (xs : Term 2) := (F xs).language.stack τ (g xs) Δ

theorem Stack.compile (h : Stack F τ w g)
    (rule : ∀ T : Slot 2, T.arity = (F .zero).arity → Procedure T Δ A) :
    Nonempty (Batch L w (stack F τ g Δ) (statement F τ A)) :=
  MinimumFold.Pack.ContextCode.Vary.family h.frame h.expr h.good h.valid h.ctx rule

def change (τ : Slots 2 n) (x y z : Term n)
    (e : Proof hypotheses (.eq (S.code f) (S.code (unpack (pack r))))) :
    Proof hypotheses (.eq (S.form τ (.eq (.ternary (unpack (pack r)) x y z) (.ternary r x y z)))
      (S.form τ (.eq (.ternary f x y z) (.ternary r x y z)))) :=
  mapTwo .nodeCode (.refl _) (mapTwo .nodeCode
    (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode (.refl _) (mapTwo .nodeCode e.symmEq (.refl _))))
    (.refl _))

theorem wires (h : Stack F τ w g)
    (room : PackRoom (F .zero))
    (lt : Slot.formulaPeak Procedure.fieldSchema < (F .zero).arity)
    (x y z : Term n)
    (e : ∀ xs, Proof hypotheses (.eq ((F xs).code f) ((F xs).code (unpack (pack r))))) :
    Nonempty (Batch L w (stack F τ g Δ) (statement F τ
      (.eq (.ternary f x y z) (.ternary r x y z)))) := by
  obtain ⟨p⟩ := h.compile (L := L) (Δ := Δ)
    (A := .eq (.ternary (unpack (pack r)) x y z) (.ternary r x y z))
    (fun T a => roundTrip (a.symm ▸ room.base) (a.symm ▸ lt) r x y z)
  exact ⟨p.cast (fun xs => change τ x y z (e xs))⟩

theorem menu (h : Stack F τ w g) (room : PackRoom (F .zero))
    (lt : Slot.formulaPeak Procedure.fieldSchema < (F .zero).arity)
    (D : Session) (a u : Term n) (p : Program 2)
    (rule : ∀ T : Slot 2, T.arity = (F .zero).arity → Procedure T Δ (condition room D a u p f r))
    (left : ∀ xs, Proof hypotheses (.eq ((F xs).code (dispatch (F .zero).arity room.wide))
      ((F xs).code (unpack (pack f)))))
    (right : ∀ xs, Proof hypotheses (.eq ((F xs).code (continuation (F .zero).arity room.wide))
      ((F xs).code (unpack (pack r))))) :
    Nonempty (Batch L w (stack F τ g Δ) (statement F τ (off p u))) := by
  let c := PhysicalLaunch.current D a u (continuation (F .zero).arity room.wide)
  let X := Formula.eq (c.order (dispatch (F .zero).arity room.wide)) (c.order f)
  let Y := c.returns r
  obtain ⟨m⟩ := h.compile (L := L) rule
  obtain ⟨l⟩ := wires (L := L) (Δ := Δ) h room lt c.time c.message c.input left
  obtain ⟨q⟩ := wires (L := L) (Δ := Δ) h room lt (Travel.pair c.time c.current)
    (Travel.pair c.next (Menu.originAt u)) c.input right
  have j : Batch L w (stack F τ g Δ) (statement F τ (c.rejects p r)) :=
    Batch.apply (A := statement F τ X) (B := statement F τ (c.rejects p r))
      m l (h.frame.form τ X)
  exact ⟨Batch.apply (A := statement F τ Y) (B := statement F τ (off p u))
    j q (h.frame.form τ Y)⟩

end ProofPort
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
