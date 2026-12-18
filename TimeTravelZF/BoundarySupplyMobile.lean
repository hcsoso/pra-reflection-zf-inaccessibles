import TimeTravelZF.BoundarySupplyStageContext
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

namespace Saved
open Track.Batch (Directed)
open Prefix.Check (project)
variable {Y Z : Term n}

namespace Dependencies
variable {book row : Term n}
open Travel (size)

variable {T : Term n}
open Track.Batch (packet)

namespace Scope
variable {ledger : Term n}
open Exit (neg)

namespace Coverage
variable {slots : Term n}
open Annotation (consEq)

namespace Directory
variable {dir orig ident : Term n}
open Links.History (item)

namespace Stage

namespace Mobile
variable {pool bound : Term n}

/-- The entries on the current board can be shared by several successive
cuts. The common bound allows the whole list to cross a higher return. -/
def condition (k : Nat) (driver : Program 3) (s i table log bound f x t r w m u l A B c C D : Term n) :=
  Formula.conj (Internal.lower bound (required f)) (.conj (.eq B (.unary .succ A))
    (armed k driver s i table log f x t r w m u l A B c C D))

def pattern (k : Nat) (driver : Program 3) : Formula 18 :=
  condition k driver (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

set_option maxHeartbeats 2000000 in
theorem free (k : Nat) (driver : Program 3) : QuantifierFree (pattern k driver) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem instantiate (k : Nat) (driver : Program 3) (N p table log j f x t r w m u l A B c C D : Term n) :
    (pattern k driver).subst (terms N p table log j f x t r w m u l A B c C D) = condition k driver N p table log j f x t r w m u l A B c C D := by
  simp only [pattern,terms,condition,armed,atStep,registration,ChoiceBatch.active,header,here,regs,Generate.decode,Generate.word,holds,
    ticket,useAt,Mixed.payload,Travel.denial,Env.frozen,Mixed.frameFor,dest,Exit.branch,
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



def fields : Arguments 2 18 :=
  let readL := fun x : Program 2 => leftCode.apply₁ x
  let readR := fun x : Program 2 => rightCode.apply₁ x
  let data : Program 2 := .proj 0
  let base : Program 2 := .proj 1
  (.cons (readL (readL (readL base)))
    (.cons (readR (readL base))
    (.cons (readL (readR base))
    (.cons (readR (readR base))
    (.cons (readR (readL (readL base)))
    (.cons (readL (readR (readL (readL data))))
    (.cons (readR (readR (readL (readL data))))
    (.cons (readL (readL (readR (readL data))))
    (.cons (readR (readL (readR (readL data))))
    (.cons (readL (readR (readR (readL data))))
    (.cons (readR (readR (readR (readL data))))
    (.cons (readL (readL (readR data)))
    (.cons (readL (readR (readL (readR data))))
    (.cons (readR (readR (readL (readR data))))
    (.cons (readL (readL (readR (readR data))))
    (.cons (readR (readL (readR (readR data))))
    (.cons (readL (readR (readR (readR data))))
    (.cons (readR (readR (readR (readR data))))
    .nil))))))))))))))))))

def test (k : Nat) (driver : Program 3) : Program 2 := .comp (Inputs.Test.code (pattern k driver)) fields

private def left {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) (fst x)) := unaryComp .leftCode _ ys e
private def right {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) x)) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) (snd x)) := unaryComp .rightCode _ ys e
private def readL {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (leftCode.apply₁ op) ys) x) := (left e).eqTrans (pairFields.left _ _)
private def readR {ys : Fin 2 → Term n} {op : Program 2} (e : Proof Δ (.eq (.app op ys) (pair x y))) :
    Proof Δ (.eq (.app (rightCode.apply₁ op) ys) y) := (right e).eqTrans (pairFields.right _ _)


set_option maxHeartbeats 1500000 in
def equation (k : Nat) (driver : Program 3) (N bound p table log j f x t r w m u l A B c C D : Term n) :
    Proof Δ (.eq (.binary (test k driver) (datum j f x t r w m u l A B c C D) (context (pair N bound) p table log))
      (.app (Inputs.Test.code (pattern k driver)) (terms N p table log bound f x t r w m u l A B c C D))) := by
  let ys := History.args (datum j f x t r w m u l A B c C D) (context (pair N bound) p table log)
  have input : Proof Δ (.eq (.app (.proj 0) ys) (datum j f x t r w m u l A B c C D)) := .equation (.proj 0 ys)
  have head : Proof Δ (.eq (.app (.proj 1) ys) (context (pair N bound) p table log)) := .equation (.proj 1 ys)
  refine Proof.replaceArgs (f := Inputs.Test.code (pattern k driver)) (xs := argumentTerms ys fields)
    (ys := terms N p table log bound f x t r w m u l A B c C D) (.equation (.comp _ fields ys)) ?_
  exact (Annotation.consEq (readL (readL (readL head)))
    (Annotation.consEq (readR (readL head))
    (Annotation.consEq (readL (readR head))
    (Annotation.consEq (readR (readR head))
    (Annotation.consEq (readR (readL (readL head)))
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

def encode (old : Proof Δ (condition k driver N p table log bound f x t r w m u l A B c C D)) :
    Proof Δ (Entries.valid (test k driver) (context (pair N bound) p table log) (datum j f x t r w m u l A B c C D)) := by
  rw [← instantiate] at old
  exact (equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ((Inputs.Test.correct _ (free _ _)).give old)

def decode (old : Proof Δ (Entries.valid (test k driver) (context (pair N bound) p table log) (datum j f x t r w m u l A B c C D))) :
    Proof Δ (condition k driver N p table log bound f x t r w m u l A B c C D) := by
  rw [← instantiate]
  exact (Inputs.Test.correct _ (free _ _)).take ((equation _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symmEq.eqTrans old)



end Mobile
end Stage
end Directory
end Coverage
end Scope
end Dependencies
end Saved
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
