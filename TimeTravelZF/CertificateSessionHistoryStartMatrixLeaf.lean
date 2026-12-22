import TimeTravelZF.CertificateSessionHistoryStartMatrix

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

def rejectSet {s : Site} (h : ControllerSite.At (base book) Δ u s) (kind : notSet s.tree = false)
    (off : Proof Δ (noSets u)) : Proof Δ .falsum := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> try contradiction
  case insertFailures =>
    exact .impElim (.conjLeft off) (SetBirth.insertQuoted (k := 0)
      ⟨h.eq,h.same,h.valid,fun edge => False.elim (by cases edge)⟩)
  case collection =>
    exact .impElim (.conjRight off) (SetBirth.collectQuoted (k := 0)
      ⟨h.eq,h.same,h.valid,fun edge => False.elim (by cases edge)⟩)

def numberHit {s : Site} {key : Key} (h : ControllerSite.At (base book) Δ u s)
    (eq : numberKey s = some key) : Proof Δ (holds (base book) u key) := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> simp only [numberKey,Option.some.injEq] at eq <;> try contradiction
  case witnessN =>
    subst key
    exact .conjIntro h.same (numberWitness h)
  case instanceN =>
    subst key
    have data := Quoted.numberInstance (Frozen.Registers.terminalAt 0 h trivial)
    have both := Proof.conjRight data
    have pos := Proof.conjRight both
    have present := (mapTwo Lists.member (.refl _) (Proof.conjRight pos).symmEq).eqTrans
      (Proof.conjLeft pos)
    exact .conjIntro (.conjLeft data) (.conjIntro (.conjLeft both) present)

def terminalGuard (s : Site) (u : Term n) :=
  match testOf s with
  | some key => off key u
  | none =>
    match arithmeticTest s.gamma s.tree with
    | some key => off key u
    | none => truthAt u

def guard (s : Site) (u : Term n) :=
  if notSet s.tree then
    match numberKey s with
    | some a => (holds (base book) u a).neg
    | none => terminalGuard s u
  else noSets u

def leafRule (e : List Bool) (u : Term n) :=
  Formula.imp (guard book (target book e) u) (located book u e).neg

def rejectTerminal {s : Site} (h : ControllerSite.At (base book) Δ u s)
    (leaf : Frozen.Registers.terminalLeaf s.tree)
    (checked : Proof Δ (terminalGuard s u)) : Proof Δ .falsum := by
  have term : Frozen.Registers.terminal s.tree := by
    generalize s.tree = a at leaf ⊢
    cases a <;> first | exact leaf | exact False.elim leaf
  have site := Frozen.Registers.terminalAt 0 h term
  unfold terminalGuard at checked
  cases eq : testOf s with
  | some q =>
    rw [eq] at checked
    exact .impElim checked (quotedHit site eq)
  | none =>
    rw [eq] at checked
    cases ar : arithmeticTest s.gamma s.tree with
    | some q =>
      rw [ar] at checked
      exact .impElim checked (arithmeticHit site ar)
    | none =>
      rw [ar] at checked
      exact nonzeroHit site leaf (by simp only [eq,Option.isNone_none]) ar checked

def rejectLeaf {s : Site} (h : ControllerSite.At (base book) Δ u s)
    (leaf : Quoted.remaining s.tree) (checked : Proof Δ (guard book s u)) : Proof Δ .falsum := by
  cases eq : notSet s.tree with
  | false =>
    simp only [guard,eq,Bool.false_eq_true,ite_false] at checked
    exact rejectSet book h eq checked
  | true =>
    simp only [guard,eq,ite_true] at checked
    cases num : numberKey s with
    | some key =>
      rw [num] at checked
      exact .impElim checked (numberHit book h num)
    | none =>
      rw [num] at checked
      exact rejectTerminal book h (terminalKind s leaf eq (by simp only [num,Option.isNone_none])) checked

def leafProof {e : List Bool} (mem : e ∈ leaves book (Volume.entries book))
    (u : Term n) : Proof [] (leafRule book e u) := by
  have pair := List.mem_filter.mp mem
  exact .impIntro (.impIntro (rejectLeaf book (siteAt book pair.1 (.logical (.premise .zero)))
    ((retained_iff _).mp pair.2) (.logical (.premise (.succ .zero)))))

theorem guardSub (σ : Fin n → Term m) (s : Site) (u : Term n) :
    (guard book s u).subst σ = guard book s (u.subst σ) := by
  unfold guard terminalGuard
  split
  · split
    · simp only [Formula.neg,Formula.subst,holdsSub]
    · split
      · simp only [off,Formula.neg,Formula.subst,Term.subst_unary,Term.subst_one]
      · split <;> simp only [off,Formula.neg,Formula.subst,Term.subst_unary,Term.subst_one,truthAtSub]
  · simp only [noSets,Formula.neg,Formula.subst,ruleSub]

def cost (e : List Bool) := Slot.formulaPeak (leafRule book e (.var (n := 1) 0))
def required : List (List Bool) → Nat
  | [] => 0
  | e :: es => max (cost book e) (required es)

def leafAt {e : List Bool} (mem : e ∈ leaves book (Volume.entries book))
    (cap : cost book e < slot.arity) (u : Term n) : Procedure slot Δ (leafRule book e u) := by
  let σ : Fin 1 → Term n := Fin.cases u Fin.elim0
  have h : Procedure slot Δ ((leafRule book e (.var (n := 1) 0)).subst σ) :=
    .fixed σ (leafProof book mem _) cap
  simp only [leafRule,guardSub,Formula.neg,Formula.subst,located,Volume.fromSite,code,
    Library.Encode.raw,val,TreeScan.ctx,TreeScan.fields,hd,Term.subst_binary,Term.subst_unary,
    Term.subst_zero,subjectSub,contextSub,Term.subst] at h
  exact h
end MatrixTrace
end FixedLookup
end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
