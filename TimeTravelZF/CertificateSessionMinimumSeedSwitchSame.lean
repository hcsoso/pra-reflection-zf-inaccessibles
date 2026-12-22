import TimeTravelZF.CertificateSessionMinimumSeedSwitchRender

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
open Arithmetic Arithmetic.Program PRLogic PRA PRA.Specialize Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
open Inaccessible.Deduction.Permanent.Merge.Reserve
open Service (dispatch test symbolicGate byCases constant deny retain retainSmall reflexive stopLaw)
variable {n : Nat} {Δ : List (Formula n)}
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


open Arithmetic.Certificate Scan Assembly
open TreeScan.Travel.Inputs
open Slot (compiled peak peaks)
open Template (pairMove)
variable {j m : Nat} {S T : Slot n}

def Same (S T : Slot n) (Δ : List (Formula n)) (p q : Program m) :=
  compiled T Δ (S.code p) q

namespace Same
variable {p q : Program m}

def eq (h : Same S T Δ p q) : Proof Δ (.eq (S.code p) (T.code q)) := h

def first (S : Slot n) (p : Program m) : compiled S Δ (S.code p) p := .refl _

def via {x : Term n} (a : compiled S Δ x p) (b : compiled T Δ x q) : Same S T Δ p q :=
  (Proof.symmEq a).eqTrans b

def fixed (p : Program m) (h : peak p < min S.arity T.arity) : Same S T Δ p p :=
  via (S.unaffected p (by omega)) (T.unaffected p (by omega))

def compose {f g : Program j} {a b : Arguments m j}
    (lt : j < min S.arity T.arity) (u : Same S T Δ f g)
    (v : Proof Δ (.eq (S.many a) (T.many b))) :
    Same S T Δ (.comp f a) (.comp g b) :=
  via (.compose (by omega) (first S f) (.refl _))
    (.compose (by omega) u.eq v)

def pack {a b : Fin j → Program m} (h : ∀ i, Same S T Δ (a i) (b i)) :
    Proof Δ (.eq (S.many (Test.pack a)) (T.many (Test.pack b))) := by
  induction j with
  | zero => exact .refl _
  | succ j ih =>
    simp only [Test.pack,Slot.many]
    exact mapTwo .nodeCode (h 0).eq (ih (fun i => h i.succ))

theorem belowPack {a : Fin j → Program m} (i : Fin j) :
    peak (a i) ≤ peaks (Test.pack a) := by
  induction j with
  | zero => exact Fin.elim0 i
  | succ j ih =>
    rw [Test.pack,peaks]
    refine Fin.cases (Nat.le_max_left _ _) (fun k => ?_) i
    exact Nat.le_trans (ih (a := fun j => a j.succ) k) (Nat.le_max_right _ _)

def under (t : Term m) (h : peak (Test.term t) < min S.arity T.arity)
    {a b : Fin m → Term j} (u : ∀ i, Same S T Δ (Test.term (a i)) (Test.term (b i))) :
    Same S T Δ (Test.term (t.subst a)) (Test.term (t.subst b)) := by
  match t with
  | .var i => exact u i
  | .app f xs =>
    rw [Test.term,peak] at h
    simp only [Term.subst,Test.term]
    refine compose (by omega) (fixed f (by omega)) (pack (fun i => under (xs i) ?_ u))
    exact Nat.lt_of_le_of_lt (belowPack (a := fun i => Test.term (xs i)) i) (by omega)

def three (gt : 3 < min S.arity T.arity) {f g : Program 3} {a b c e : Program m}
    (v : Same S T Δ f g) (l : Same S T Δ p q) (r : Same S T Δ a b) (s : Same S T Δ c e) :
    Same S T Δ (f.apply₃ p a c) (g.apply₃ q b e) :=
  via (.three (by omega) (first S f) (first S p) (first S a) (first S c))
    (.three (by omega) v.eq l.eq r.eq s.eq)

def two (gt : 3 < min S.arity T.arity) {f g : Program 2} {a b : Program m}
    (v : Same S T Δ f g) (l : Same S T Δ p q) (r : Same S T Δ a b) :
    Same S T Δ (f.apply₂ p a) (g.apply₂ q b) :=
  via (.two (by omega) (first S f) (first S p) (first S a))
    (.two (by omega) v.eq l.eq r.eq)

def equal (gt : 3 < min S.arity T.arity) {a b c e : Program 2}
    (u : Same S T Δ a b) (v : Same S T Δ c e) :
    Same S T Δ (equalP a c) (equalP b e) :=
  via (Code.equal (by omega) (first S a) (first S c))
    (Code.equal (by omega) u.eq v.eq)

def bit (gt : 3 < min S.arity T.arity) {a b c e : Program 2}
    (u : Same S T Δ a b) (v : Same S T Δ c e) :
    Same S T Δ (andP a c) (andP b e) :=
  via (Code.bit (by omega) (first S a) (first S c))
    (Code.bit (by omega) u.eq v.eq)

end Same

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
