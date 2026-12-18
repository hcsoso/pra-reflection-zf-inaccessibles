import TimeTravelZF.BoundaryTableNestedEnabled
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

open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Direct (cutWidth)
open Saved.Dependencies.Scope.Coverage.Directory.Stage.Mobile.RoofStep.Higher.Control renaming recover → recoverCurrent
variable {scanner : Program 3}

namespace SourceLog

/-- A nonzero continuation denotes the earlier left child. The zero code
is reserved for services and has no such source obligation. -/
def facts (k : Nat) (scanner : Program 3) (p j f l w ctx : Term n) :=
  Formula.conj (TreeScan.provesAt scanner l (TreeScan.push f ctx))
    (.conj (WidthScan.valid l (size (Env.obj w)))
    (.conj (covered k p l) (Env.live j (Env.obj w))))

def rule (k : Nat) (scanner : Program 3) (p j f l w ctx : Term n) :=
  Formula.imp (nonzeroTerm l) (facts k scanner p j f l w ctx)

def schema (k : Nat) (scanner : Program 3) : Formula 6 :=
  rule k scanner (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)

def args (p j f l w ctx : Term n) : Fin 6 → Term n :=
  Fin.cases p (Fin.cases j (Fin.cases f (Fin.cases l (Fin.cases w (Fin.cases ctx Fin.elim0)))))

theorem free (k : Nat) (scanner : Program 3) : QuantifierFree (schema k scanner) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .falsum | exact .eq _ _

theorem inst (k : Nat) (scanner : Program 3) (p j f l w ctx : Term n) :
    (schema k scanner).subst (args p j f l w ctx) = rule k scanner p j f l w ctx := by
  simp only [schema,args,rule,facts,nonzeroTerm,Formula.neg,TreeScan.provesAt,TreeScan.push,
    WidthScan.valid,WidthScan.run,WidthScan.key,WidthScan.reserve,plus,covered,Env.live,
    Env.peak,Env.obj,Internal.lower,demand,Placement.summary,size,pair,fst,snd,
    Formula.subst,Term.subst_one,Term.subst_zero,Term.subst_binary,Term.subst_unary,Term.subst]
  all_goals rfl

def fields : Arguments 2 6 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let row := R (R (.proj 0))
  let site := L row
  let body := R (R (R site))
  let entry := L (R row)
  .cons (.proj 1) (.cons (L site) (.cons (L (R (.proj 0)))
    (.cons (L body) (.cons (R body) (.cons (L (R entry)) .nil)))))

def inspect (k : Nat) (scanner : Program 3) : Program 2 :=
  .comp (Test.code (schema k scanner)) fields

def holds (k : Nat) (scanner : Program 3) (p log : Term n) :=
  Entries.allAt (inspect k scanner) log p

def checkEq (k : Nat) (scanner : Program 3) (p t r : Term n) :
    Proof Δ (.eq (.binary (inspect k scanner) (Links.target t r) p)
      (.app (Test.code (schema k scanner)) (args p (Annotation.origin t) (sourceF r)
        (Annotation.left t) (Annotation.frame t) (Links.context r)))) := by
  let σ := Path.binaryArgs (Links.target t r) p
  have input : Proof Δ (.eq (.app (.proj 0) σ) (Links.target t r)) := .equation (.proj 0 σ)
  have rest := Path.Copy.R input
  have row := Path.Copy.R rest
  have site := Path.Copy.L row
  have body := Path.Copy.R (Path.Copy.R (Path.Copy.R site))
  have ent := Path.Copy.L (Path.Copy.R row)
  refine Proof.replaceArgs (xs := argumentTerms σ fields) (.equation (.comp _ fields σ)) ?_
  exact consEq (.equation (.proj 1 σ)) (consEq (Path.Copy.L site)
    (consEq (Path.Copy.L rest) (consEq (Path.Copy.L body) (consEq (Path.Copy.R body)
    (consEq (Path.Copy.L (Path.Copy.R ent)) (fun j => Fin.elim0 j))))))

def initial (k : Nat) (scanner : Program 3) (p : Term n) :
    Proof Δ (holds k scanner p .zero) := Entries.nil _ _

def write (old : Proof Δ (holds k scanner p log))
    (new : Proof Δ (rule k scanner p (Annotation.origin t) (sourceF r)
      (Annotation.left t) (Annotation.frame t) (Links.context r))) :
    Proof Δ (holds k scanner p (Travel.snoc log (Links.target t r))) := by
  rw [← inst] at new
  exact Entries.append old ((checkEq _ _ _ _ _).eqTrans ((Test.correct _ (free _ _)).give new))

def read (old : Proof Δ (holds k scanner p log))
    (slot : Proof Δ (Travel.slot log i (Links.target t r))) :
    Proof Δ (rule k scanner p (Annotation.origin t) (sourceF r)
      (Annotation.left t) (Annotation.frame t) (Links.context r)) := by
  rw [← inst]
  exact (Test.correct _ (free _ _)).take ((checkEq _ _ _ _ _).symmEq.eqTrans (Entries.get old slot))

def selected (old : Proof Δ (holds k scanner p log))
    (rows : Proof Δ (valid k N table P b log bound y ctx xs cs))
    (deny : Proof Δ (mem ctx (Exit.neg f)))
    (nz : Proof Δ (nonzeroTerm (Annotation.left (note (selectedKey ctx cs f))))) :
    let z := selectedKey ctx cs f
    Proof Δ (facts k scanner p (Annotation.origin (note z)) (source z)
      (Annotation.left (note z)) (Annotation.frame (note z)) (savedCtx z)) := by
  have recovered := Proof.conjRight (fromContext rows deny)
  have ticket := Proof.conjLeft (Proof.conjLeft recovered)
  exact .impElim (read old (.conjLeft (.conjRight (.conjLeft (.conjRight ticket))))) nz

end SourceLog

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
