import TimeTravelZF.CertificateScanTableLookupFrame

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
variable {u : Term n} {k : Nat}

open TreeScan.Separate
open SetBirth.Loaded.Permit (SetKeys.insertRule)
open Dynamic.Session.UnaryRead (changeLeaf)

def notSet : Aux.Tree → Bool
  | .insertFailures .. | .collection .. => false
  | _ => true

def rest (es : List Index.Key) := es.filter (fun e => notSet (target e).tree)

def noSets (u : Term n) :=
  Formula.conj (ruleAt SetKeys.insertRule (.zero 3) u).neg (ruleAt Replace.rule (.zero 3) u).neg

def rejectSet {s : Site} (h : ControllerSite.At base Δ u s) (kind : notSet s.tree = false)
    (off : Proof Δ (noSets u)) : Proof Δ .falsum := by
  obtain ⟨t,o,m,Γ⟩ := s
  cases t <;> try contradiction
  case insertFailures =>
    exact .impElim (.conjLeft off) (SetBirth.insertQuoted (k := 0)
      ⟨h.eq,h.same,h.valid,fun edge => False.elim (by cases edge)⟩)
  case collection =>
    exact .impElim (.conjRight off) (SetBirth.collectQuoted (k := 0)
      ⟨h.eq,h.same,h.valid,fun edge => False.elim (by cases edge)⟩)

def restore (es : List Index.Key) (subset : es ⊆ Index.entries)
    (off : Proof Δ (noSets u)) (h : Proof Δ (absent u (rest es))) :
    Proof Δ (absent u es) := by
  match es with
  | [] => exact .refl _
  | e :: es =>
    have subTail : es ⊆ Index.entries := fun _ mem => subset (List.mem_cons_of_mem e mem)
    cases eq : notSet (target e).tree with
    | true =>
      have both : Proof Δ (.conj (located u e).neg (absent u (rest es))) := by
        simpa only [rest,List.filter_cons,eq,ite_true,absent] using h
      exact .conjIntro (.conjLeft both) (restore es subTail off (.conjRight both))
    | false =>
      have tail : Proof Δ (absent u (rest es)) := by
        simpa only [rest,List.filter_cons,eq,Bool.false_eq_true,ite_false] using h
      have mem := subset (List.mem_cons_self ..)
      refine .conjIntro (.impIntro ?_) (restore es subTail off tail)
      exact rejectSet (siteAt mem (.logical (.premise .zero))) eq (PRA.under _ off)
termination_by structural es

def restoreLaw (es : List Index.Key) (u : Term n) :=
  Formula.imp (noSets u) (.imp (absent u (rest es)) (absent u es))

def restoreProof (es : List Index.Key) (subset : es ⊆ Index.entries) (u : Term n) :
    Proof [] (restoreLaw es u) :=
  .impIntro (.impIntro (restore es subset (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))

def restoreAt (es : List Index.Key) (subset : es ⊆ Index.entries)
    (bound : Slot.formulaPeak (restoreLaw es (.var (n := 1) 0)) < slot.arity) (u : Term n) :
    Procedure slot Δ (restoreLaw es u) := by
  let σ : Fin 1 → Term n := Fin.cases u Fin.elim0
  have h : Procedure slot Δ ((restoreLaw es (.var (n := 1) 0)).subst σ) :=
    .fixed σ (restoreProof es subset _) bound
  simp only [restoreLaw,noSets,Formula.neg,Formula.subst,ruleSub,absentSub,Term.subst] at h
  exact h

end FixedLookup

end TimeTravelZF.Arithmetic.Certificate.Parameter.ScanTable
