import TimeTravelZF.BoundarySupplyDirectoryRoot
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

/-- The new parent does not yet have a page. Its rows must be live
before the cut. Older rows already have their archive certificates. -/
def either (k : Nat) (driver : Program 3) (g i table log j f x t r w m u l A B c C D : Term n) :=
  Formula.imp (valid k (header g).budget (here k driver g i).log table log j f x t r w m u l A B c C D).neg
    (.conj (.eq j (size log)) (.conj (.eq B (.unary .succ A))
      (armed k driver g i table log f x t r w m u l A B c C D)))

def pattern (k : Nat) (driver : Program 3) : Formula 18 :=
  either k driver (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

set_option maxHeartbeats 2000000 in
theorem free (k : Nat) (driver : Program 3) : QuantifierFree (pattern k driver) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
theorem instantiate (k : Nat) (driver : Program 3) (N p table log j f x t r w m u l A B c C D : Term n) :
    (pattern k driver).subst (terms N p table log j f x t r w m u l A B c C D) = either k driver N p table log j f x t r w m u l A B c C D := by
  simp only [pattern,terms,either,Formula.neg,armed,atStep,registration,ChoiceBatch.active,header,here,regs,Generate.decode,Generate.word,valid,anchored,onPage,board,index,Inputs.inRange,Env.get,holds,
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
