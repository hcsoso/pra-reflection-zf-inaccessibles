import TimeTravelZF.BoundaryTableNestedDispatch
set_option pp.maxSteps 500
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

namespace Nested
open Track.Batch (baseAt packet images)
open Annotation (consEq)
variable {bound v₀ : Term n}

open Track.Batch (Directed)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control (riseSaved)
variable {dst : Term n}

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (carryAgreement)
open Copy
namespace Shelf
open ProofTree.Context (owner equalEnv)
open Parametric.Checked (give take)
variable {Y Z : Term n} {src₀ dst₀ : Row n}

namespace Fresh
variable {shelf : Term n}
open Lowering

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct.Feedback
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.Positive.FirstCut (pairCommand pairEq)
variable {init : Program 1} {rest decide : Program 3} {one : Bool}

namespace Dispatch

namespace Decode
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (proofValue)

def payload (pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  (pair (pair (pair pc (pair F l)) (pair R (pair log w))) (pair (pair xs (pair ctx ann)) (pair kids (pair cs shelf))))

def branch (pc R w ctx xs cs log shelf : Term n) :=
  tagged 3 (pair (pair pc R) (pair w (pair (pair ctx xs) (pair cs (pair log shelf)))))

/-- Read the intermediate register word from the queue, without evaluating the driver. -/
def rebuild (k : Nat) (g mid pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  let N := (header g).budget
  let now := Generate.decode mid
  let b := debit now.board
  let x := Series.handle k N now.log b .zero 0
  let z := Series.handle k N now.log b .zero 1
  let u := Series.body k N now.log b .zero 1
  let A := time k N now.log b .zero 0
  let B := time k N now.log b .zero 1
  let key := roof A N (indices x)
  let mark := roof B N (indices z)
  let note := Annotation.encode x z x key mark (Prefix.Check.body k u) key pc l w xs
  let r := reference log F ctx ann kids
  let ptr := record (packet note r (Env.obj w)) u .zero A B N (indices x) (indices z)
  let val := Travel.denial x z (dest l pc w) xs
  let cert := TreeScan.node (Cert.header (Exit.neg F) val w ptr) .zero .zero
  branch (.binary skipLeft pc l) R w (TreeScan.push (Exit.neg F) ctx)
    (TreeScan.push val xs) (TreeScan.push cert cs) (append log note r) (Travel.snoc shelf cs)

def output (k : Nat) (driver : Program 3) (g i pc F l R log w xs ctx ann kids cs shelf : Term n) :=
  branch (.binary skipLeft pc l) R w (TreeScan.push (Exit.neg F) ctx)
    (TreeScan.push (proofValue k driver g i pc l w xs) xs)
    (TreeScan.push (certAt k driver g i pc F l log w xs ctx ann kids) cs)
    (extendedLog k driver g i pc F l log w xs ctx ann kids) (Travel.snoc shelf cs)

theorem actual (k : Nat) (driver : Program 3) (g i pc F l R log w xs ctx ann kids cs shelf : Term n) :
    rebuild k g (regs k driver g (.unary .succ i)) pc F l R log w xs ctx ann kids cs shelf =
      output k driver g i pc F l R log w xs ctx ann kids cs shelf := rfl

def template (k : Nat) : Term 14 :=
  rebuild k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13)

def values (g mid pc F l R log w xs ctx ann kids cs shelf : Term n) : Fin 14 → Term n :=
  (Fin.cases g (Fin.cases mid (Fin.cases pc (Fin.cases F (Fin.cases l (Fin.cases R (Fin.cases log (Fin.cases w (Fin.cases xs (Fin.cases ctx (Fin.cases ann (Fin.cases kids (Fin.cases cs (Fin.cases shelf Fin.elim0))))))))))))))

set_option maxHeartbeats 800000 in
set_option linter.unusedSimpArgs false in
theorem subst (k : Nat) (g mid pc F l R log w xs ctx ann kids cs shelf : Term n) :
    (template k).subst (values g mid pc F l R log w xs ctx ann kids cs shelf) =
      rebuild k g mid pc F l R log w xs ctx ann kids cs shelf := by
  simp only [template,values,rebuild,branch,tagged,header,Generate.decode,debit,chargedBody,
    Target.body,Target.pair,parts,companions,charge,Command.pointer,controls,
    Series.handle,Series.body,Series.logAt,Series.stage,Series.flag,roofLabel,time,
    Prefix.Check.body,Prefix.Check.entries,mapped,afterBirth,enlarged,Permanent.glue,Permanent.arrows,
    Permanent.tag,Target.savedPage,width,indices,roof,Annotation.encode,reference,Links.ref,
    record,packet,Env.obj,Travel.denial,Env.frozen,dest,Exit.branch,TreeScan.node,Cert.header,
    Exit.neg,TreeScan.push,append,Links.target,Links.record,Links.number,sourceF,Links.fixedPart,
    Links.site,Annotation.origin,Annotation.pivot,counter,Annotation.left,Annotation.frame,
    Ledger.entry,Annotation.page,Links.context,Annotation.deps,Links.notes,Links.children,
    Travel.snoc,Travel.size,tagTerm,pair,fst,snd,Term.subst_one,Term.subst_zero,Term.numeral,
    Term.subst_ternary,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  all_goals rfl

end Decode

end Dispatch

end Fresh
end Shelf
end Nested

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
