import TimeTravelZF.CertificateScanTableLiteralRoute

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
def target (e : List Bool) := e.foldl Library.advance (Volume.start book)
def base := Volume.rule book clashRule

def leaves (es : List (List Bool)) := es.filter (fun e => retained (target book e).tree)

def located (u : Term n) (e : List Bool) :=
  Volume.fromSite (target book e) (Read.subject u) (Read.context u)

/-- A finite conjunction, with one premise per remaining address.
The empty list makes no assumption. -/
def absent (u : Term n) : List (List Bool) → Formula n
  | [] => .eq .zero .zero
  | e :: es => .conj (located book u e).neg (absent u es)

def lookupAbsent {es : List (List Bool)} {e : List Bool}
    (mem : e ∈ es) (h : Proof Δ (absent book u es)) : Proof Δ (located book u e).neg := by
  match es with
  | [] => exact False.elim (List.not_mem_nil mem)
  | a :: es =>
    by_cases eq : e = a
    · subst a
      exact .conjLeft h
    · exact lookupAbsent ((List.mem_cons.mp mem).resolve_left eq) (.conjRight h)
termination_by structural es

open Aux TreeScan.Library
open Aux.Replay.Numeric.Source.Quote (form)
variable {site : Site}

def instAt {A : Aux.F} {t : Aux.Tree} {o m idx : Nat} {Γ : Aux.Ctx}
    (at₀ : ControllerSite.At (base book) Δ u ⟨.instanceAt A idx t,o,m,Γ⟩) :
    Proof Δ (ruleAt TreeScan.Inst.rule (base book) u) := by
  obtain ⟨⟨pos,rfl⟩,checked⟩ := at₀.valid
  simp only [Aux.Tree.check,Bool.and_eq_true,containsAt_iff] at checked
  have ea := Encode.ident (Δ := Δ) (form A)
  have eb := (Quoted.instantiate (Δ := Δ) A idx).symmEq
  have yes := Encode.presentAt at₀.same pos eb
  have no := Encode.presentAt at₀.same checked.1.2 (Encode.tag 8 (Encode.tag 10 ea))
  have shape := Encode.one 7 (Encode.join ea (numeralEquation Encode.args idx)) at₀.same
    (Encode.tip eb (Encode.cons (Encode.tag 8 eb) at₀.same))
  exact Quoted.openInstance (at₀.eq.eqTrans shape) (TreeScan.Inst.principalEq _ _ _)
    (TreeScan.Inst.childEq _ _ _) no yes
    (Volume.promote book (TreeScan.clash .here (presentTail _ yes) (presentHead _ _)))

def siteAt {e : List Bool} (mem : e ∈ Volume.entries book)
    (hit : Proof Δ (located book u e)) : ControllerSite.At (base book) Δ u (target book e) := by
  have valid := Volume.readValid book mem
  exact ControllerSite.fromPath valid.2 hit (fun edge => Volume.accept book _ (valid.1.append edge))

def eliminate (at₀ : ControllerSite.At (base book) Δ u site)
    (off : Proof Δ (Scan.exhausted (base book) u))
    (more : Quoted.remaining site.tree → Proof Δ .falsum) : Proof Δ .falsum := by
  obtain ⟨tree,o,m,Γ⟩ := site
  have b := Proof.conjRight off
  have c := Proof.conjRight b
  have d := Proof.conjRight c
  have e := Proof.conjRight d
  have f := Proof.conjRight e
  cases tree
  case keep => exact .impElim (.conjLeft off) (ControllerSite.keep at₀)
  case cut => exact .impElim (.conjLeft b) (ControllerSite.cut at₀)
  case clash => exact .impElim (.conjLeft c) (ControllerSite.clash at₀)
  case unpack => exact .impElim (.conjLeft d) (ControllerSite.unpack at₀)
  case witness => exact .impElim (.conjLeft e) (ControllerSite.witness at₀)
  case split => exact .impElim (.conjLeft f) (ControllerSite.split at₀)
  case instanceAt => exact .impElim (.conjRight f) (instAt book at₀)
  case doubleNeg => exact False.elim at₀.valid.1
  all_goals exact more trivial

def refuteSite {es : List (List Bool)} {e : List Bool}
    (subset : es ⊆ Volume.entries book) (mem : e ∈ es)
    (off : Proof Δ (excluded (base book) u))
    (none : Proof Δ (absent book u (leaves book es)))
    (hit : Proof Δ (located book u e)) : Proof Δ .falsum := by
  have atSite := siteAt book (subset mem) hit
  refine eliminate book atSite (exhaustion off) ?_
  intro leaf
  have key : e ∈ leaves book es := List.mem_filter.mpr ⟨mem,(retained_iff _).mpr leaf⟩
  exact .impElim (lookupAbsent book key none) hit

def read (es : List (List Bool)) (u y z : Term n) :=
  Dynamic.Session.UnaryRead.readAt (Volume.lookup book es) (Read.subject u) (Read.context u) y z

def law (es : List (List Bool)) (u y z : Term n) :=
  Formula.imp (excluded (base book) u)
    (.imp (absent book u (leaves book es)) (read book es u y z).neg)

def identify {e : List Bool} (mem : e ∈ Volume.entries book)
    (same : Proof Δ (.eq (TreeScan.ctx (Read.subject u)) (Read.context u)))
    (hit : Proof Δ (.eq (Read.subject u) (Volume.address book e))) :
    Proof Δ (located book u e) := by
  exact .conjIntro (hit.eqTrans (Volume.exactAddress book (Volume.readValid book mem).1)) same

def proof (es : List (List Bool)) (subset : es ⊆ Volume.entries book)
    (u y z : Term n) : Proof [] (law book es u y z) := by
  let Γ := [read book es u y z, absent book u (leaves book es), excluded (base book) u]
  have h : Proof Γ (read book es u y z) := .logical (.premise .zero)
  refine .impIntro (.impIntro (.impIntro (Volume.elim (x := Read.subject u) (l := y) (r := z)
    book es (.conjRight h) ?_)))
  intro e mem
  refine .impIntro (refuteSite book (u := u) subset mem
    (.logical (.premise (.succ (.succ (.succ .zero)))))
    (.logical (.premise (.succ (.succ .zero)))) ?_)
  exact identify book (subset mem) (PRA.under _ (.conjLeft h)) assumeEq

variable {m : Nat}
theorem absentSub (σ : Fin n → Term m) (u : Term n) (es : List (List Bool)) :
    (absent book u es).subst σ = absent book (u.subst σ) es := by
  induction es with
  | nil => simp only [absent,Formula.subst,Term.subst_zero]
  | cons e es ih =>
    simp only [absent,Formula.subst,Formula.neg,ih,located,Volume.fromSite,code,Library.Encode.raw,val,
      TreeScan.ctx,TreeScan.fields,hd,Term.subst_binary,Term.subst_unary,Term.subst_zero,
      subjectSub,contextSub]

def schema (es : List (List Bool)) : Formula 3 := law book es (.var 0) (.var 1) (.var 2)

theorem substitute (σ : Fin 3 → Term n) (es : List (List Bool)) :
    (schema book es).subst σ = law book es (σ 0) (σ 1) (σ 2) := by
  simp only [schema,law,excluded,Formula.neg,Formula.subst,Read.subst,ruleSub,absentSub,read,
    Dynamic.Session.UnaryRead.readAt,TreeScan.ctx,TreeScan.fields,hd,Term.subst_ternary,
    Term.subst_unary,Term.subst_one,subjectSub,contextSub,Term.subst]

def instantiate (es : List (List Bool)) (subset : es ⊆ Volume.entries book)
    (bound : Slot.formulaPeak (schema book es) < slot.arity) (u y z : Term n) :
    Procedure slot Δ (law book es u y z) := by
  let σ := input u y z
  have h : Procedure slot Δ ((schema book es).subst σ) := .fixed σ (proof book es subset _ _ _) bound
  rw [substitute] at h
  exact h

open FixedBook (full middle)
open Dynamic.Session.Prune (others)
open NumberGate.LiteralPass.MatrixRead renaming lookup → volumeLookup

structure Margin (book : Inaccessible.Induction.Transfer.Book) (t : Slot 2) : Prop where
  lookupRule : Slot.formulaPeak (stable (volumeLookup book)) < t.arity
  paths : Slot.formulaPeak (schema book (Volume.entries book)) < t.arity

def capacity : Capacity (Margin book) := by derive_capacity

def stableLookup (x y z a d : Term n) :
    Proof [] (independent (volumeLookup book) x y z a d) :=
  .impIntro (Volume.elim (x := x) (l := y) (r := z) book (Volume.entries book) assumeEq
    (fun e h => .impIntro (Volume.intro book (Volume.entries book) e a d h assumeEq)))

def toFull (room : Room slot) (fits : Margin book slot) (r : Program 3) :
    Transfers slot (base book) (full r (volumeLookup book)) := by
  have space := room.book.room.scan
  have lower : Transfers slot clashRule (middle r) := by
    intro m Γ x
    have h : Procedure slot (TreeScan.accepted clashRule x :: Γ) (TreeScan.accepted clashRule x) :=
      .logical (.premise .zero)
    exact .impIntro (Lift.accepts space FixedBook.listRule
      ((clashToReader space room.clash r x).impElim h))
  intro m Γ x
  exact liftOverlay space lower (volumeLookup book) (stableLookup book _ _ _ _ _) fits.lookupRule x

def down (room : Room slot) (fits : Margin book slot) (r : Program 3)
    (off : Procedure slot Δ (Frozen.Registers.disabled (full r (volumeLookup book)) u))
    (more : Procedure slot Δ (others (full r (volumeLookup book)) u)) :
    Procedure slot Δ (excluded (base book) u) := by
  have space := room.book.room.scan
  have gt := space.wide
  have step : Transfers slot (base book) (full r (volumeLookup book)) := toFull book room fits r
  have nr := pullRead space step (u := u) off.conjLeft
  have nc := pull gt step (Lift.cut _ _ _ _ _) room.book.lift.cutOk off.conjRight.conjLeft
  have na := pull gt step (ignore (clash _ _ _ _ _)) room.clashRuleOk more.conjRight.conjRight.conjRight
  have np := pull gt step (Lift.unary 3 _ _ _ _ _ _ _) room.book.lift.unpackOk off.conjRight.conjRight.conjLeft
  have nw := pull gt step (Lift.unary 6 _ _ _ _ _ _ _) room.book.lift.witnessOk off.conjRight.conjRight.conjRight
  have ns := pull gt step (ignore (split _ _ _ _ _)) room.splitRuleOk more.conjRight.conjRight.conjLeft
  have ni := pull gt step (inst _ _ _ _ _) room.instRuleOk more.conjRight.conjLeft
  exact join gt nr (join gt nc (join gt na (join gt np (join gt nw (join gt ns ni)))))

def gather (gt : 3 < slot.arity) (es : List (List Bool))
    (cases : ∀ e ∈ es, Procedure slot Δ (located book u e).neg) :
    Procedure slot Δ (absent book u es) := by
  match es with
  | [] => exact .small gt (.refl _)
  | a :: es =>
    exact join gt (cases a (List.mem_cons_self ..))
      (gather gt es (fun e h => cases e (List.mem_cons_of_mem a h)))
termination_by structural es

def reject (room : Room slot) (fits : Margin book slot) (r : Program 3)
    (off : Procedure slot Δ (Frozen.Registers.disabled (full r (volumeLookup book)) u))
    (more : Procedure slot Δ (others (full r (volumeLookup book)) u))
    (gone : Procedure slot Δ (absent book u (leaves book (Volume.entries book)))) :
    Procedure slot Δ (outerMiss r (volumeLookup book) u) := by
  let q := full r (volumeLookup book)
  have avoid := down book room fits r off more
  exact ((instantiate book (Volume.entries book) (fun _ h => h) fits.paths u
    (.unary (TreeScan.scan q) (TreeScan.lhs (Read.subject u)))
    (.unary (TreeScan.scan q) (TreeScan.rhs (Read.subject u)))).impElim avoid).impElim gone

def rejectAt (room : Room slot) (fits : Margin book slot) (r : Program 3)
    (off : Procedure slot Δ (Frozen.Registers.disabled (full r (volumeLookup book)) u))
    (more : Procedure slot Δ (others (full r (volumeLookup book)) u))
    (cases : ∀ (p : List Bool) (s : Site), Reach (Volume.start book) p s → s.Valid →
      Quoted.remaining s.tree → Procedure slot Δ
        (Volume.fromSite s (Read.subject u) (Read.context u)).neg) :
    Procedure slot Δ (outerMiss r (volumeLookup book) u) := by
  refine reject book room fits r off more (gather book room.book.room.scan.wide _ ?_)
  intro p mem
  have pair := List.mem_filter.mp mem
  have valid := Volume.readValid book pair.1
  exact cases p _ valid.1 valid.2 ((retained_iff _).mp pair.2)

end MatrixTrace
end FixedLookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
