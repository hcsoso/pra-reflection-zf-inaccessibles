import TimeTravelZF.BoundaryTablePackingRun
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
open Saved.Dependencies (datum context fields terms unpair)
open Travel (size)
variable {book row : Term n} {src₀ dst₀ : Row n}

open Saved.Dependencies.Scope
open Saved.Dependencies.Scope.Coverage (indexOf)
variable {ledger dir vault shelf : Term n}

namespace Resume
open Track.Batch (packet)
variable {T Y Z : Term n}

open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (callAtWidth computedCall cutGrade)
open Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Queue (cons event driverCode pop emit)
variable {init : Program 1} {advance rest : Program 3}

open Cert.Vault
open Annotation (consEq)

def pagePattern (k : Nat) : Formula 18 :=
  onPage k (.var 0) (.var 1) (.var 4) (.var 2) (.var 3) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

set_option maxHeartbeats 2000000 in
theorem pageFree (k : Nat) : QuantifierFree (pagePattern k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem pageInst (k : Nat) (N p table log j f x t r w m u l A B c C D : Term n) :
    (pagePattern k).subst (terms N p table log j f x t r w m u l A B c C D) = onPage k N p j table log f x t r w m u l A B c C D := by
  simp only [pagePattern,terms,onPage,ByTable.holds,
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

def reindex {t' r' : Term n} (et : Proof Δ (.eq t t')) (er : Proof Δ (.eq r r'))
    (ok : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    Proof Δ (onPage k N p v table log f x t' r' w m u l A B c C D) := by
  rw [← pageInst] at ok ⊢
  refine Annotation.transport (pageFree _) ?_ ok
  exact consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq et (consEq er (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (consEq (.refl _) (fun i => Fin.elim0 i))))))))))))))))))

def leafData (f x t r : Term n) :=
  TreeScan.node (Cert.header (Exit.neg f) x t r) .zero .zero

def projectLeaf (old : Proof Δ (onPage k N p v table log f x t r w m u l A B c C D)) :
    let d := leafData f x t r
    Proof Δ (onPage k N p v table log f x (Cert.note d) (Cert.pointer d) w m u l A B c C D) := by
  have e : Proof Δ (.eq (Cert.details (leafData f x t r)) (pair t r)) :=
    (mapOne .rightCode ((mapOne .rightCode (headEq _ _)).eqTrans (pairFields.right _ _))).eqTrans
      (pairFields.right _ _)
  exact reindex (Annotation.head e).symmEq (Annotation.tail e).symmEq old

end Resume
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
