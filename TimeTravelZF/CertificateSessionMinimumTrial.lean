import TimeTravelZF.CertificateSessionMinimumOpaqueCodes
import TimeTravelZF.CertificateSessionMinimumSearchPorts
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Trial
open Program PRLogic PRA Scan Assembly Parameter
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal

open FamilyCode (ready grade moving physical pages checks)
open Inaccessible.Induction.Provenance
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Transfer.Dest renaming inspect → oldTest, sites → oldSites
variable (z : Fields) (k : Nat) (P : Ports)


open Inaccessible.Deduction.Permanent.Merge.Reserve
open History.Generate.Command
open Restart.Cutoff.Guarded
variable {m n j : Nat}
set_option maxHeartbeats 3800000


open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer.SetBirth.Loaded.Permit renaming code → permitCode
open TreeScan.Travel.Agreement.ProofTree.Depth.Ledger renaming funded → fundedProgram
open Mode.Screen

set_option maxRecDepth 5000


open MinimumFold (Search)


open Dynamic.Session.MinimumBody.Opaque (Codes Head Tail)
variable (C : Codes) (x y p : Term 2) (S : Slot 2) {Ξ : List (Formula 2)}

/-- Keep the controller symbols and first five unary channels in place. -/
def extend : Slot 2 :=
  { S with
    symbols := fun
      | 3 => .binary C.nextSearch.test x p
      | 4 => .binary C.resumeSearch.test x p
      | 5 => .binary C.nextSearch.take x p
      | 6 => .binary C.resumeSearch.take x p
      | 7 => C.nextSearch.symbol y p
      | 8 => C.resumeSearch.symbol y p
      | i => S.symbols i
    unarySymbols := fun
      | 5 => .binary C.gateSearch.test x p
      | 6 => C.gateSearch.symbol y p
      | i => S.unarySymbols i }

def good (ok : S.Good Ξ) : (extend C x y p S).Good Ξ := by
  intro i
  match i with
  | 0 => exact ok 0
  | 1 => exact ok 1
  | 2 => exact ok 2
  | 3 => exact Search.safeOk 3 C.check x p
  | 4 => exact Search.safeOk 3 C.physical x p
  | 5 => exact Search.safeOk 3 C.next x p
  | 6 => exact Search.safeOk 3 C.resume x p
  | 7 => exact (Search.mk (.zero 3) C.check C.next).valid y p
  | 8 => exact (Search.mk (.zero 3) C.physical C.resume).valid y p
  | i+9 => exact ok (i+9)



def head (w : 7 < S.arity) : Head :=
  ⟨unaryMark (.proj (⟨4, by omega⟩ : Fin S.arity)),
    S.auxiliary ⟨2,by omega⟩, S.auxiliary ⟨3,by omega⟩, S.auxiliary ⟨4,by omega⟩, S.auxiliary ⟨5,by omega⟩⟩

def atHead (wide : 7 < S.arity) : C.AtHead (extend C x y p S) Ξ x p (head S wide) := by
  let T := extend C x y p S
  constructor
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (unaryMark (.proj (⟨4, by change _ < S.arity; omega⟩ : Fin T.arity)))))
    rw [markCode]
    exact (RootCode.yes _ _ (Search.safeOk 1 (Search.legacy C.gate).test x p)).symmEq
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨2,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨3,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨4,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨5,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _

def tail (w : 7 < S.arity) : Tail :=
  ⟨unaryMark (.proj (⟨5, by omega⟩ : Fin S.arity)),
    S.auxiliary ⟨6,by omega⟩, S.auxiliary ⟨7,by omega⟩⟩

def atTail (wide : 7 < S.arity) : C.AtTail (extend C x y p S) Ξ y p (tail S wide) := by
  let T := extend C x y p S
  constructor
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (unaryMark (.proj (⟨5, by change _ < S.arity; omega⟩ : Fin T.arity)))))
    rw [markCode]
    exact (RootCode.yes _ _ ((Search.legacy C.gate).valid y p)).symmEq
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨6,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _
  · unfold compiled
    change Proof Ξ (.eq _ (T.code (T.auxiliary ⟨7,by change _ < S.arity; omega⟩)))
    rw [replaceAuxiliary]
    exact .refl _

end TimeTravelZF.Arithmetic.Certificate.Parameter.Slot.Trial
