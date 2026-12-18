import TimeTravelZF.BoundaryTablePhysicalAnchor
set_option autoImplicit false
namespace TimeTravelZF.Inaccessible.Deduction.Permanent
open Arithmetic Arithmetic.Program PRLogic PRA Stopping
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal Script.Scan TreeScan
open TreeScan.Travel TreeScan.Travel.Grid
variable {n k : Nat} {Δ : List (Formula n)} {b i j x y d a g c : Term n}

variable {N p u v s t r m : Term n}
open Target (packed savedPage runBatch)
open Source (cell)

namespace Merge
variable {z w q : Term n}

open Sequence.Journey (addr)
variable {l o f h : Term n}

namespace Reserve
variable {A B C D E F L H J : Term n}

namespace History
variable {R S : Term n}

namespace Generate
variable {policy : Program 3}

namespace Command
variable {cfg : Header n} {src : Row n} {e : Term n}

namespace Launch
variable {driver : Program 3}

namespace BankSeed
variable {X W I U V : Term n}

namespace Numerals
variable {M : Term n}

namespace Batch
variable {P Q : Term n}

namespace Supply
open Travel.Agreement Travel.Agreement.ProofTree.Depth
open TreeScan.Library (Site Reach)
open TreeScan.Library.Encode (code val)
open Source.Quote (num)
variable {pc xs : Term n} {idx depth nums : Nat} {term : Aux.Num} {Γ : Aux.Ctx}
variable {PC EnvCode Values fallback : Program 3}

namespace Physical
open ChoiceBatch (Link linked)
variable {log ctx cs key mark pivot tick₁ tick₂ credit hist₁ hist₂ : Term n}

open Travel.Agreement.ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Track.Batch (noteAt refAt)
variable {receiver : Term n}


namespace Opening
namespace Birth
open Cert.Vault.Special
open Prefix.Check (entries)
variable {ar past : Term n}

namespace OrdinaryCall
variable {table frame deps ann kids : Term n}

open Annotation (keyDot markDot keyData markData counter)
open Travel.Funding (required depth demand)

namespace TableCopy

namespace PhysicalBook
open Saved
open Saved.Dependencies (datum context terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

def valid (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :=
  Formula.conj (.eq B (.unary .succ A)) (anchored k N p table log j f x t r w m u l A B c C D)

def pattern (k : Nat) : Formula 18 :=
  valid k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

set_option maxHeartbeats 2000000 in
theorem free (k : Nat) : QuantifierFree (pattern k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem instantiate (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :
    (pattern k).subst (terms N p table log j f x t r w m u l A B c C D) = valid k N p table log j f x t r w m u l A B c C D := by
  simp only [pattern,terms,valid,anchored,onPage,Saved.board,Saved.index,Inputs.inRange,Env.get,ByTable.holds,
    ByTable.ticket,ByTable.useAt,nonzeroTerm,Formula.neg,Mixed.payload,Travel.denial,Env.frozen,Mixed.frameFor,dest,Exit.branch,
    recordAt,Denials.live,Denials.held,Travel.slot,Placement.part,Placement.tailAt,Placement.entries,
    Travel.drop,Travel.cat,Internal.lower,required,Funding.cost,Funding.reserve,Travel.plus,
    Funding.depth,demand,Placement.summary,Travel.width,Travel.dots,Travel.same,Travel.graph,
    Travel.stamp,Travel.credit,Travel.history,Travel.snoc,pointsTo,Links.number,sourceF,
    Links.context,Links.notes,Links.children,Links.site,fixedPart,Links.record,Links.target,
    Inputs.Archive.Ledger.entry,Annotation.page,Annotation.deps,Annotation.frame,Annotation.left,
    Annotation.pivot,counter,Annotation.origin,keyData,markData,keyDot,markDot,compatible,
    Links.shape,Denials.rank,ObjectWalk.Mixed.ready,ObjectWalk.Mixed.onNote,ObjectWalk.Mixed.exactRows,
    Rows.pending,Rows.positions,Rows.selects,Inputs.aligned,Inputs.passes,Inputs.bad,Inputs.bundle,
    Env.obj,ObjectWalk.Joint.mask,Travel.mapped,snapshot,Prefix.Check.paged,Prefix.Check.body,
    Prefix.Check.entries,indices,width,parts,controls,archive,ChoiceBatch.linked,companions,
    Return.ordinary,Return.same,mem,inBoard,dot,Command.pointer,size,TreeScan.push,fst,snd,pair,
    Formula.subst,Term.subst_ternary,Term.subst_unary,Term.subst_binary,Term.subst_zero,Term.subst_one,
    Term.numeral,Term.subst,Fin.cases_zero]
  all_goals rfl

def test (k : Nat) : Program 2 := .comp (Inputs.Test.code (pattern k)) Saved.Dependencies.fields

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def readL {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def readR {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)


set_option maxHeartbeats 1500000 in
def equation (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :
    Proof Δ (.eq (.binary (test k) (datum j f x t r w m u l A B c C D) (context N p table log))
      (.app (Inputs.Test.code (pattern k)) (terms N p table log j f x t r w m u l A B c C D))) := by
  let ys := History.args (datum j f x t r w m u l A B c C D) (context N p table log)
  have input : Proof Δ (.eq (.app (.proj 0) ys) (datum j f x t r w m u l A B c C D)) := .equation (.proj 0 ys)
  have head : Proof Δ (.eq (.app (.proj 1) ys) (context N p table log)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Inputs.Test.code (pattern k)) (xs := argumentTerms ys Saved.Dependencies.fields)
    (ys := terms N p table log j f x t r w m u l A B c C D) (.equation (.comp _ Saved.Dependencies.fields ys)) ?_
  exact (Annotation.consEq (readL (readL head))
    (Annotation.consEq (readR (readL head))
    (Annotation.consEq (readL (readR head))
    (Annotation.consEq (readR (readR head))
    (Annotation.consEq (readL (readL (readL input)))
    (Annotation.consEq (readL (readR (readL (readL input))))
    (Annotation.consEq (readR (readR (readL (readL input))))
    (Annotation.consEq (readL (readL (readR (readL input))))
    (Annotation.consEq (readR (readL (readR (readL input))))
    (Annotation.consEq (readL (readR (readR (readL input))))
    (Annotation.consEq (readR (readR (readR (readL input))))
    (Annotation.consEq (readL (readL (readR input)))
    (Annotation.consEq (readL (readR (readL (readR input))))
    (Annotation.consEq (readR (readR (readL (readR input))))
    (Annotation.consEq (readL (readL (readR (readR input))))
    (Annotation.consEq (readR (readL (readR (readR input))))
    (Annotation.consEq (readL (readR (readR (readR input))))
    (Annotation.consEq (readR (readR (readR (readR input))))
    (fun i => Fin.elim0 i)))))))))))))))))))

def encode (old : Proof Δ (valid k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (Entries.valid (test k) (context N p table log) (datum j f x t r w m u l A B c C D)) := by
  rw [← instantiate] at old
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free _)).give old)

def decode (old : Proof Δ (Entries.valid (test k) (context N p table log) (datum j f x t r w m u l A B c C D))) :
    Proof Δ (valid k N p table log j f x t r w m u l A B c C D) := by
  rw [← instantiate]
  exact (Inputs.Test.correct _ (free _)).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans old)

def checked (k : Nat) (N p table log book : Term n) :=
  Entries.allAt (test k) book (context N p table log)

def empty (k : Nat) (N p table log : Term n) :
    Proof Δ (checked k N p table log .zero) := Entries.nil _ _

def read (all : Proof Δ (checked k N p table log book))
    (hit : Proof Δ (Travel.slot book i (datum j f x t r w m u l A B c C D))) :
    Proof Δ (valid k N p table log j f x t r w m u l A B c C D) :=
  decode (Entries.get all hit)

def add (all : Proof Δ (checked k N p table log book))
    (new : Proof Δ (valid k N p table log j f x t r w m u l A B c C D)) :
    Proof Δ (checked k N p table log (Travel.snoc book (datum j f x t r w m u l A B c C D))) :=
  Entries.append all (encode new)

def move (all : Proof Δ (checked k N p table log book))
    (step : ∀ {U : Formula n} {j f x t r w m u l A B c C D : Term n},
      Proof (U :: Δ) (anchored k N p table log j f x t r w m u l A B c C D) →
      Proof (U :: Δ) (anchored k N P table s j f x t r w m u l A B c C D)) :
    Proof Δ (checked k N P table s book) := by
  refine Entries.build (.impIntro ?_)
  let a := Inputs.witness (Entries.step (test k)) (size book) (pair book (context N P table s))
  let row := Env.get book a
  let U := Inputs.inRange book a
  have eq := unpair (Δ := U :: Δ) row
  have hit := (Inputs.available (g := book) (i := a) (Δ := U :: Δ) assumeEq).eqTrans
    (mapOne .succ eq.symmEq)
  have data := read (PRA.under _ all) hit
  have newer := step (Proof.conjRight data)
  exact (mapTwo (test k) eq.symmEq (.refl _)).eqTrans
    (encode (.conjIntro (.conjLeft data) newer))

def extendLog (y : Term n) (all : Proof Δ (checked k N p table log book)) :
    Proof Δ (checked k N p table (Travel.snoc log y) book) :=
  move all (fun h => growLog y h)

def extendArchive (b : Term n) (all : Proof Δ (checked k N p table log book)) :
    Proof Δ (checked k N (savedPage p b) table log book) :=
  move all (fun h => growArchive b h)

def rebase (eq : Proof Δ (.eq P p)) (all : Proof Δ (checked k N p table log book)) :
    Proof Δ (checked k N P table log book) :=
  move all (fun h => relocate (PRA.under _ eq) h)

end PhysicalBook
end TableCopy
end OrdinaryCall
end Birth
end Opening
end Physical
end Supply
end Batch
end Numerals
end BankSeed
end Launch
end Command
end Generate
end History
end Reserve
end Merge
end TimeTravelZF.Inaccessible.Deduction.Permanent
