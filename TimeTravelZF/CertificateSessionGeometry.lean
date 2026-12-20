import TimeTravelZF.CertificateModeFilter
import TimeTravelZF.CertificateApplicationWidth

set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Arithmetic Arithmetic.Program PRLogic Arithmetic.Certificate.Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan.Travel
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command
open TimeTravelZF.RestartEngine.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Mixed renaming check → checks
variable {n m k : Nat} {Δ : List (Formula n)} {b g c a idx : Term n} {pol : Program 3}

open Deduction Deduction.Permanent Deduction.Permanent.Merge.Reserve
open History History.Generate Launch.BankSeed.Numerals
open PRA PRA.Specialize TreeScan TreeScan.Travel.Grid Stopping
variable {s r z : Term n} {slot : Slot 2}
set_option maxHeartbeats 4000000

namespace Geometry

open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded


def holds (k : Nat) (r : Term n) :=
  let dst := Generate.decode r
  Formula.conj (.conj (Capped.atBoard k dst) (Zone.atBoard k dst))
    (.conj (MixedDiagonal.atBoard k dst)
      (.conj (BankTrace.atBoard k dst) (BankTrace.Span.atBoard k dst)))

theorem subHolds (σ : Fin n → Term m) (k : Nat) (r : Term n) :
    (holds k r).subst σ = holds k (r.subst σ) := by
  unfold holds
  simp only [Formula.subst]
  (subst_formulas Capped.atBoard Zone.atBoard MixedDiagonal.atBoard BankTrace.atBoard BankTrace.Span.atBoard)
  all_goals simp only [Generate.decode,fst,snd,Term.subst_unary]

def stepLaw (k : Nat) (x r z s : Term n) :=
  Formula.imp (.eq s (.ternary (Batch.Mixed.machine k) x r z))
    (.imp (Batch.Mixed.guard k x r z) (.imp (holds k r) (holds k s)))

def stepProof (k : Nat) (x r z s : Term n) : Proof [] (stepLaw k x r z s) := by
  let Γ := [holds k r, Batch.Mixed.guard k x r z,
    Formula.eq s (.ternary (Batch.Mixed.machine k) x r z)]
  have e : Proof Γ (.eq s (.ternary (Batch.Mixed.machine k) x r z)) :=
    .logical (.premise (.succ (.succ .zero)))
  have out := e.eqTrans (Batch.Mixed.machineEq _ _ _ _)
  have ok : Proof Γ (Batch.Mixed.guard k x r z) := .logical (.premise (.succ .zero))
  have old : Proof Γ (holds k r) := .logical (.premise .zero)
  have h := Proof.conjLeft old
  have b := Proof.conjRight old
  have d := Proof.conjRight b
  exact .impIntro (.impIntro (.impIntro (.conjIntro
    (.conjIntro (Capped.advanceWord out ok (.conjLeft h)) (Zone.advanceWord out ok (.conjRight h)))
    (.conjIntro (MixedDiagonal.advanceWord out ok (.conjLeft b))
      (.conjIntro (BankTrace.advanceWord out ok (.conjLeft d))
        (BankTrace.Span.advanceWord out ok (.conjRight d)))))))

def seedLaw (k : Nat) (c a s : Term n) :=
  Formula.imp (.eq s (.unary (firstRow k) (Launch.root k c a))) (holds k s)

def seedProof (k : Nat) (c a s : Term n) : Proof [] (seedLaw k c a s) := by
  let g := Launch.root k c a
  let E := Formula.eq s (.unary (firstRow k) g)
  have h : Proof [E] E := .logical (.premise .zero)
  have e := h.eqTrans (recBase g (firstRow k) (Batch.Mixed.tick k (.zero 3))).symmEq
  have seed := Restart.transport (matched e) (.refl _) (start k (.zero 3) c a)
  have geom := Proof.conjRight seed
  have rest := Proof.conjRight geom
  have bank := Proof.conjRight rest
  exact .impIntro (.conjIntro (.conjLeft geom) (.conjIntro (.conjLeft rest)
    (.conjIntro (.conjLeft bank) (.conjLeft (.conjRight bank)))))

def seedSchema (k : Nat) : Formula 3 := seedLaw k (.var 0) (.var 1) (.var 2)
def stepSchema (k : Nat) : Formula 4 := stepLaw k (.var 0) (.var 1) (.var 2) (.var 3)

structure Fits (k : Nat) (slot : Slot 2) : Prop where
  wide : 3 < slot.arity
  seed : Slot.formulaPeak (seedSchema k) < slot.arity
  advance : Slot.formulaPeak (stepSchema k) < slot.arity

def beginAt (room : Fits k slot) (pol : Program 3) (c a : Term n) :
    Procedure slot Δ (holds k (reg k pol (Launch.root k c a) .zero)) := by
  let g := Launch.root k c a
  let f := triple c a (reg k pol g .zero)
  have h : Procedure slot Δ ((seedSchema k).subst f) := .fixed f (seedProof k _ _ _) room.seed
  simp only [seedSchema,seedLaw,Formula.subst,subHolds,Term.subst_unary,rootSub,Term.subst] at h
  exact h.impElim (.small room.wide ⟨recBase g (firstRow k) (Batch.Mixed.tick k pol),fun _ _ => trivial⟩)

def advance (room : Fits k slot) (pol : Program 3) (g i : Term n)
    (h : Procedure slot Δ (testAt k pol g i))
    (old : Procedure slot Δ (holds k (reg k pol g i))) :
    Procedure slot Δ (holds k (reg k pol g (.unary .succ i))) := by
  let f : Fin 4 → Term n := Fin.cases (fst g)
    (triple (reg k pol g i) (instruction k pol g i) (reg k pol g (.unary .succ i)))
  have r : Procedure slot Δ ((stepSchema k).subst f) := .fixed f (stepProof k _ _ _ _) room.advance
  simp only [stepSchema,stepLaw,Formula.subst,guardSub,subHolds,Term.subst_ternary,Term.subst] at r
  exact ((r.impElim (.small room.wide (stepRegister k pol g i))).impElim h).impElim old

end Geometry
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
