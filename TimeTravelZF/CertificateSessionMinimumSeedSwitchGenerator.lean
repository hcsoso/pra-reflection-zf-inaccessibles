import TimeTravelZF.CertificateSessionMinimumSeedSwitchCode
import TimeTravelZF.CertificateSessionMinimumSeedScannerEngines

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


namespace Respond
open Arithmetic.Certificate
open Arithmetic.Certificate.Uniform.Fields.SeedScanner

open TreeScan.Travel.Inputs
open Scan Assembly
open Slot (compiled)
open Pattern (substNum)
open ScanTable.LaunchCode (mainCode auxCode)
variable (gt : 3 < d) (r : Engines)
variable {s x y z : Term n}

def wire (d : Nat) (s x y z : Term n) : Slot n :=
  ⟨d,fun
    | 0 => s
    | 1 => x
    | 2 => y
    | _+3 => z,fun _ => .zero⟩

def inner (gt : 3 < d) : Program 3 :=
  let M : Slot 2 := wire d .zero .zero .zero .zero
  choose (Slot.marker d) (M.auxiliary ⟨0,Nat.lt_trans (by decide : 0 < 3) gt⟩)
    (M.auxiliary ⟨1,Nat.lt_trans (by decide : 1 < 3) gt⟩)
    (M.auxiliary ⟨2,Nat.lt_trans (by decide : 2 < 3) gt⟩)

def pick (gt : 3 < d) (s x y z : Term n) := (wire d s x y z).code (inner gt)

def legal (a : Proof Δ (symbolOk (.numeral 3) s)) (b : Proof Δ (symbolOk (.numeral 3) x))
    (c : Proof Δ (symbolOk (.numeral 3) y)) (e : Proof Δ (symbolOk (.numeral 3) z)) :
    Proof Δ (symbolOk (.numeral 3) (pick gt s x y z)) := by
  have ok : (wire d s x y z).Good Δ
    | 0 => a
    | 1 => b
    | 2 => c
    | _+3 => e
  exact Slot.valid ok (inner gt)

def agreement (space : Code.capacity.width ≤ d) (s x y z : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (.eq (Code.selected s x y z) (pick gt s x y z)) := by
  let M := wire d s x y z
  exact Code.selectedCode (Code.capacity.fits M space) (mainCode M)
    (auxCode M ⟨0,Nat.lt_trans (by decide : 0 < 3) gt⟩)
    (auxCode M ⟨1,Nat.lt_trans (by decide : 1 < 3) gt⟩)
    (auxCode M ⟨2,Nat.lt_trans (by decide : 2 < 3) gt⟩)

theorem subWire {m : Nat} (σ : Fin n → Term m) :
    PathFold.Packed.Rename.slot σ (wire d s x y z) =
      wire d (s.subst σ) (x.subst σ) (y.subst σ) (z.subst σ) := by
  unfold PathFold.Packed.Rename.slot wire
  congr 1
  · funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl
  · funext _
    exact Term.subst_zero _

theorem subPick {m : Nat} (σ : Fin n → Term m) :
    (pick gt s x y z).subst σ =
      pick gt (s.subst σ) (x.subst σ) (y.subst σ) (z.subst σ) := by
  rw [pick,PathFold.Packed.Rename.subCode,subWire]
  rfl

def single (r : Engines) (m e i : Term n) :=
  RootCode.guardThree (Term.ternary r.reply m e i)

def layer (gt : 3 < d) (r : Engines) : Term 5 :=
  pick gt (.var 4) (r.item (.var 2) (.var 3) (.var 0))
    (single r (.var 2) (.var 3) (.var 0)) (.var 1)

def base := Test.term (.numeral (n := 3) (program (.zero 3)))
def build (gt : 3 < d) (r : Engines) := base.recNat (Test.term (layer gt r))
def value (gt : 3 < d) (r : Engines) (i m e s : Term n) :=
  Term.app (build gt r) (Fin.cases i (TreeScan.input m e s))

theorem subValue {m : Nat} (σ : Fin n → Term m) :
    (value gt r x y z s).subst σ =
      value gt r (x.subst σ) (y.subst σ) (z.subst σ) (s.subst σ) := by
  unfold value
  rw [Term.subst]
  congr 1
  funext i
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun j => Fin.elim0 j)))) i <;> rfl

def zeroEq (m e s : Term n) :
    Proof Δ (.eq (value gt r .zero m e s) (.numeral (program (.zero 3)))) := by
  have h := Test.termEq (Δ := Δ) (TreeScan.input m e s) (.numeral (program (.zero 3)))
  rw [substNum] at h
  exact Proof.eqTrans (.equation (.recZero base _ (TreeScan.input m e s))) h

def nextEq (i m e s : Term n) :
    Proof Δ (.eq (value gt r (.unary .succ i) m e s)
      (pick gt s (r.item m e i) (single r m e i) (value gt r i m e s))) := by
  let σ : Fin 5 → Term n := Fin.cases i (Fin.cases (value gt r i m e s) (TreeScan.input m e s))
  have h := Test.termEq (Δ := Δ) σ (layer gt r)
  simp only [layer,subPick,Engines.item,single,RootCode.guardThree,RootCode.guardTerm,
    Term.subst_ternary,Term.subst_binary,substNum,Term.subst] at h
  exact Proof.eqTrans (.equation (.recSucc base _ (TreeScan.input m e s) i)) h

def valid (i m e : Term n) (a : Proof Δ (symbolOk (.numeral 3) s)) :
    Proof Δ (symbolOk (.numeral 3) (value gt r i m e s)) := by
  let A := Formula.imp (symbolOk (.numeral 3) (rise s))
    (symbolOk (.numeral 3) (value gt r (.var 0) (rise m) (rise e) (rise s)))
  have h : Proof Δ (.all A) := by
    refine .induction A (.imp (.eq _ _) (.eq _ _)) ?_ ?_
    · simp only [A,symbolOk,Formula.instantiate,Formula.subst,
        Term.subst_binary,subValue,Term.subst_one,substNum,dropRise,Term.subst,Fin.cases_zero]
      exact .impIntro (SeedSymbols.move (zeroEq gt r m e s) (fixedSymbol (.zero 3)))
    · simp only [A,symbolOk,atSuccessor,Formula.subst,
        Term.subst_binary,subValue,Term.subst_one,substNum,stepRise,Term.subst,Fin.cases_zero]
      exact .impIntro (.impIntro (SeedSymbols.move (nextEq gt r (.var 0) (rise m) (rise e) (rise s))
        (legal gt (.logical (.premise .zero)) (RootCode.guardThreeOk _) (RootCode.guardThreeOk _)
          (.impElim (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))))
  have law := Proof.allElim i h
  simp only [A,symbolOk,Formula.instantiate,Formula.subst,Term.subst_binary,subValue,
    Term.subst_one,substNum,dropRise,Term.subst,Fin.cases_zero] at law
  exact law.impElim a

def next (space : Code.capacity.width ≤ d) (i m e s : Term 2) {Γ : List (Formula 2)} :
    Proof Γ (.eq (value gt r (.unary .succ i) m e s)
      (Code.selected s (r.item m e i) (single r m e i) (value gt r i m e s))) :=
  (nextEq gt r i m e s).eqTrans (agreement gt space _ _ _ _).symmEq

end Respond

end Switch
end PhysicalLaunch
end Session
end TimeTravelZF.Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded.Dynamic
