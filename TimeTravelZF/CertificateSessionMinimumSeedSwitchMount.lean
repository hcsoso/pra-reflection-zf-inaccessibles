import TimeTravelZF.CertificateSessionMinimumSeedSwitchSource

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
variable (space : Visible.width ≤ d) (r : Engines) (k : Nat)
set_option maxHeartbeats 350000

/-- Ternary positions 10, 11, and 12 hold respectively the scanner for
the two children, the entire specialization menu, and its response.
The scanner at 0 and the unary controller channels are unchanged. -/
def put (S : Slot n) (q tests out : Term n) : Slot n :=
  { S with symbols := fun j =>
      if j = 10 then q else if j = 11 then tests else if j = 12 then out else S.symbols j }

def readerAt (k : Nat) (u : Term 2) :=
  ScannerCode.scanner (PathCode.either 3 (ScannerCode.closed bad (Uniform.Fields.SeedScanner.address u)) (r.menu k))

def readerOk (k : Nat) (u : Term 2) :
    Proof Γ (symbolOk (.numeral 3) (readerAt r k u)) :=
  SeedSymbols.scanner (SeedSymbols.either
    (SeedSymbols.closed (checkedBinary _) (checkedBinary _)) (r.valid (Specialize.extra k) _ _ _))

def response (s : Term 2) :=
  Respond.value (Visible.wide space) r (.var 0) (.var 0) (.var 1) s

def frame (u : Term 2) (S : Slot 2) :=
  put S (readerAt r k u) (r.menu k) (response space r (readerAt r k u))

def good (u : Term 2) (ok : slot.Good Γ) : (frame space r k u slot).Good Γ := by
  intro j
  unfold frame put
  dsimp only
  split
  · exact readerOk r k u
  split
  · exact r.valid (Specialize.extra k) _ _ _
  split
  · exact Respond.valid (Visible.wide space) r _ _ _ (readerOk r k u)
  · exact ok j

theorem rename {b : Nat} (ρ : Fin n → Term b) (S : Slot n) (s x y : Term n) :
    Rename.slot ρ (put S s x y) =
      put (Rename.slot ρ S) (s.subst ρ) (x.subst ρ) (y.subst ρ) := by
  unfold Rename.slot put
  congr 1
  funext j
  dsimp only
  split
  · rfl
  split
  · rfl
  split <;> rfl

def template (u : Term 2) (U : Slot 3) : Slot 3 :=
  put U (lift (readerAt r k u)) (lift (r.menu k)) (lift (response space r (readerAt r k u)))

theorem specialize (u xs : Term 2) (U : Slot 3) :
    Rename.slot (bind xs) (template space r k u U) =
      frame space r k u (Rename.slot (bind xs) U) := by
  rw [template,rename,liftEq,liftEq,liftEq]
  rfl

theorem varying (u : Term 2) {F : Term 2 → Slot 2} (h : Frame F) :
    Frame (fun x => frame space r k u (F x)) := by
  obtain ⟨U,hU⟩ := h
  exact ⟨template space r k u U,fun x => by rw [specialize,hU]⟩

def stack (u : Term 2) {F : Term 2 → Slot 2} {σ : Slots 2 n} {g : Term 2 → Term 2}
    (h : ProofPort.Stack F σ w g) :
    ProofPort.Stack (fun x => frame space r k u (F x)) σ w g :=
  ⟨varying space r k u h.frame,h.expr,fun x => good space r k u (h.good x),h.valid,h.ctx⟩

include space in
theorem many : 11 < d :=
  (Visible.capacity.fits (⟨d,fun _ => .zero,fun _ => .zero⟩ : Slot 2)
    (Nat.max_le.mp space).1).code.large

def marker (space : Visible.width ≤ d) (j : Fin 3) : Program 3 :=
  .comp (.proj ⟨9+j.val,by have n := many space; omega⟩) (Slot.blanks d)

def tests := marker space 1
def reader := marker space 0
def reply := marker space 2
def key := Switch.active (reader space) (Specialize.extra k) (tests space)

end Mount

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
