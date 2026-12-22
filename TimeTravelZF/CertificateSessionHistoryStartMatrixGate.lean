import TimeTravelZF.CertificateSessionHistoryStartMatrixLeaf

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
open Program PRLogic PRA
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open TreeScan TreeScan.Travel
variable {n : Nat} {Δ : List (Formula n)} {slot : Slot 2}
variable {i j x y z : Term n}
set_option maxHeartbeats 600000
set_option pp.maxSteps 330

open Inaccessible.Induction.Provenance.Restart.Cutoff.Guarded
open Dynamic.Session.UnaryRead (gateResult evaluate live)
open Script.Scan
variable {q : Program 3} {g : Term n}

open Dynamic.Session.Prune (branch negative)
open Inaccessible.Induction.Transfer.Index (legacy)
variable {a b outer : Program 3}

open Inaccessible.Induction.Transfer
open Inaccessible.Induction.Provenance
open Inaccessible.Theory.Compile.TowerReplay (rules)
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer (ControllerSite.At)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection.Cross.Vault.Outer
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Shelf.Fresh.Dispatch.Decode.SourceLog.Schedule.Controller.Labels.Active.Edges.Source.Selected.Tail.Book.Collection (Replay.headPair Replay.inputs Replay.data)
namespace FixedLookup
variable {u : Term n}

namespace MatrixTrace
variable (book : Inaccessible.Induction.Transfer.Book)
open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table.Blocked (numberWitness)
open Numeric.Menu (Key)
open FixedBook (full)
open NumberGate (off truthAt testOf quotedHit arithmeticTest arithmeticHit nonzeroHit truthAtSub Part)
open NumberGate.LiteralPass.MatrixRead renaming lookup → volumeLookup
variable {m k : Nat} {p : Program 2}
open SetBirth.Loaded.Permit.Collect.Shared.Reentry.OrdinaryRoute.Table
open Inaccessible.Induction.Transfer.Funded (Model)
open Frozen.Registers (Listed)
open Blocked.Complete (stock stage10)
open NumberGate (testedPart arithPart menu silentAt quiet splitMenu)
open NumberGate.LiteralPass (remainingThree exclude)
open Dynamic.Session.Prune (others)

structure Coverage (book : Inaccessible.Induction.Transfer.Book) (p : Program 2) where
  successor : Part (Literal.gateCode Literal.successorBody) p
  ordinary : ∀ {e : List Bool} {t : Program 2}, e ∈ Volume.entries book →
    testOf (target book e) = some t → Part t p
  arithmetic : ∀ {e : List Bool} {t : Program 2}, e ∈ Volume.entries book →
    arithmeticTest (target book e).gamma (target book e).tree = some t → Part t p

def stockPaths {M : Model} {init : Program 1} {rest scanner : Program 3}
    (root : Blocked.Entry (Volume.sites book) M k init (Numeric.LeastLeaf.chain k rest) scanner)
    (cat : M.catalogue = Volume.bodies book)
    (succ : Part (Literal.gateCode Literal.successorBody) root.key) :
    Coverage book (stock (book := book) (rest := rest) root).entry.key where
  successor := succ.thenAt (NumberGate.viaRoot (book := book) (rest := rest) root)
  ordinary := by
    intro e t mem eq
    have ok := Volume.readValid book mem
    exact testedPart (book := book) (rest := rest) root cat (.matrix ok.1) ok.2 eq
  arithmetic := by
    intro e t mem eq
    exact arithPart (book := book) (rest := (Numeric.GraphLeaf.graph (Numeric.GapLeaf.plan
      (Numeric.DownLeaf.plan (Numeric.Common.plan k (Numeric.FreshBank.plan k
        (Numeric.SupplyRow.plan (Numeric.UpRow.plan rest))))))))
      (stage10 (book := book) (rest := rest) root) (.matrix (Volume.readValid book mem).1) eq

def terminalRead (gt : 3 < slot.arity) (paths : Coverage book p)
    {e : List Bool} (mem : e ∈ Volume.entries book)
    (checked : Procedure slot Δ (truthAt u)) (miss : Procedure slot Δ (off p u)) :
    Procedure slot Δ (terminalGuard (target book e) u) := by
  unfold terminalGuard
  cases eq : testOf (target book e) with
  | some key => exact (paths.ordinary mem eq).subgate gt miss
  | none =>
    cases ar : arithmeticTest (target book e).gamma (target book e).tree with
    | some key => exact (paths.arithmetic mem ar).subgate gt miss
    | none => exact checked

def moveNumber (room : Room slot) (fits : Margin book slot) (r : Program 3) (a : Key)
    (h : Procedure slot Δ (holds (base book) u a)) :
    Procedure slot Δ (holds (full r (volumeLookup book)) u a) := by
  cases a with
  | applyAt => exact h
  | bind Γ A =>
    have gt := room.book.room.scan.wide
    exact join gt h.conjLeft (join gt h.conjRight.conjLeft
      (join gt h.conjRight.conjRight.conjLeft
        (moveCheck room.book.room.scan (toFull book room fits r) h.conjRight.conjRight.conjRight)))

def readGuard (room : Room slot) (fits : Margin book slot) (r : Program 3) (paths : Coverage book p)
    {e : List Bool} (mem : e ∈ Volume.entries book)
    (sets : Procedure slot Δ (noSets u)) (checked : Procedure slot Δ (truthAt u))
    (miss : Procedure slot Δ (off (menu (full r (volumeLookup book)) p (Volume.numbers book k)) u)) :
    Procedure slot Δ (guard book (target book e) u) := by
  have gt := room.book.room.scan.wide
  unfold guard
  split
  · cases eq : numberKey (target book e) with
    | none =>
      exact terminalRead book gt paths mem checked (splitMenu gt _ miss).conjLeft
    | some a =>
      have key : a ∈ Volume.numbers book k :=
        Volume.numeric book (Volume.readValid book mem).1 (keyAt eq)
      have denied := silentAt gt _ key (quiet gt miss)
      refine .impElim (.impIntro (.impIntro (.impElim (.logical (.premise (.succ .zero))) ?_))) denied
      exact moveNumber book room fits r a (.logical (.premise .zero))
  · exact sets

def allAbsent (room : Room slot) (fits : Margin book slot) (r : Program 3) (paths : Coverage book p)
    (es : List (List Bool)) (sub : es ⊆ leaves book (Volume.entries book))
    (cap : required book es < slot.arity)
    (sets : Procedure slot Δ (noSets u)) (checked : Procedure slot Δ (truthAt u))
    (miss : Procedure slot Δ (off (menu (full r (volumeLookup book)) p (Volume.numbers book k)) u)) :
    Procedure slot Δ (absent book u es) := by
  have gt := room.book.room.scan.wide
  match es with
  | [] => exact .small gt (.refl _)
  | e :: es =>
    have mem := sub (List.mem_cons_self ..)
    have rule := leafAt (Δ := Δ) book mem (Nat.lt_of_le_of_lt (Nat.le_max_left _ (required book es)) cap) u
    exact join gt (rule.impElim (readGuard book room fits r paths (List.mem_filter.mp mem).1 sets checked miss))
      (allAbsent room fits r paths es (fun _ h => sub (List.mem_cons_of_mem e h))
        (Nat.lt_of_le_of_lt (Nat.le_max_right (cost book e) _) cap) sets checked miss)
termination_by structural es

structure Bounds (book : Inaccessible.Induction.Transfer.Book) (s : Slot 2) : Prop where
  lookup : Room s
  paths : Margin book s
  gates : required book (leaves book (Volume.entries book)) < s.arity

def bounds : Capacity (Bounds book) := by derive_capacity

def discharge (room : Bounds book slot) (r : Program 3) (paths : Coverage book p)
    (src : Procedure slot Δ (Bridge.source (full r (volumeLookup book)) u))
    (sets : Procedure slot Δ (noSets u)) (checked : Procedure slot Δ (truthAt u))
    (three : Procedure slot Δ (remainingThree (full r (volumeLookup book)) u))
    (miss : Procedure slot Δ (off (menu (full r (volumeLookup book)) p (Volume.numbers book k)) u)) :
    Procedure slot Δ (outerMiss r (volumeLookup book) u) := by
  have gt := room.lookup.book.room.scan.wide
  have no := (splitMenu gt _ miss).conjLeft
  have succ := exclude gt paths.successor (full r (volumeLookup book)) no
  exact reject book room.lookup room.paths r src.conjLeft (join gt succ three)
    (allAbsent book room.lookup room.paths r paths _ (fun _ h => h) room.gates sets checked miss)

end MatrixTrace
end FixedLookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
