import TimeTravelZF.TripAgreementProofTreeDepthLedgerSealReceive

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z k m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Depth
open Library
open Reindex Lowering Placement Funding
open Cert.Vault.Special
variable {ctx xs ann refs stack trees ms cs pc : Term n} {R : Formula n}
open Exit Annotation
variable {driver : Program 4} {gate : Program 1}
open Track.Batch

open Inputs (pick)
open Library.Encode Source.Quote
variable {idx o m : Nat} {path : List Bool} {Γ : Ctx}
namespace Ledger
variable {labels next flag mark : Term n}
namespace Seal.Keep
variable {tape bound more limit : Term n}
variable {dst : Term n}

open Context (owner checks)
open Move (proofAt canonical)

def ready (labels tape bound limit s c : Term n) :=
  Formula.conj (Stay.synced labels s) (.conj (Internal.lower limit bound) (Tree.ok labels tape bound s c))
def sourceAt (labels tape bound limit N p s log c : Term n) :=
  Formula.conj (valid N p s log (owner c) (Move.form c) (proofAt c) c)
    (.conj (ready labels tape bound limit s c) (TreeCheck.ok labels s c))
def claim (labels next tape bound more limit N p s log dst c : Term n) :=
  Formula.imp (sourceAt labels tape bound limit N p s log c) (Tree.ok next more limit dst c)
def schema : Formula 12 := claim (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11)
def values (labels next tape bound more limit N p s log dst c : Term n) : Fin 12 → Term n :=
  Fin.cases labels (Fin.cases next (Fin.cases tape (Fin.cases bound (Fin.cases more (Fin.cases limit (Fin.cases N (Fin.cases p (Fin.cases s
    (Fin.cases log (Fin.cases dst (Fin.cases c Fin.elim0)))))))))))
theorem free : QuantifierFree schema := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
theorem inst (labels next tape bound more limit N p s log dst c : Term n) :
    schema.subst (values labels next tape bound more limit N p s log dst c) = claim labels next tape bound more limit N p s log dst c := by
  simp only [schema,claim,sourceAt,owner,Move.form,proofAt,valid,child,ProofTree.stamp,Cert.header,pointer,
    details,node,ready,Internal.lower,Tree.ok,Tree.value,TreeCheck.ok,TreeCheck.value,value,config,lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,
    Stay.synced,Support.clock,Color.Picture.all,Entries.allAt,Inputs.passes,Inputs.bad,dots,size,
    Term.subst_binary,Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  all_goals rfl

def params (labels next tape bound more limit N p s log dst : Term n) :=
  pair (pair (pair labels next) (pair (pair tape bound) (pair more limit))) (Transport.params N p s log dst)
def fields : Arguments 2 12 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let z := R (.proj 1)
  let b := L z
  let cfg := L (L (.proj 1))
  let old := L (R (L (.proj 1)))
  let dst := R (R (L (.proj 1)))
  .cons (L cfg) (.cons (R cfg) (.cons (L old) (.cons (R old) (.cons (L dst) (.cons (R dst) (.cons (L b) (.cons (L (R b))
    (.cons (L (R (R b))) (.cons (R (R (R b))) (.cons (R z) (.cons (.proj 0) .nil)))))))))))
def test : Program 2 := .comp (Test.code schema) fields
def below (labels next tape bound more limit N p s log dst i : Term n) := Inputs.passes test i (params labels next tape bound more limit N p s log dst)

open Path.Copy (L)
def testEq (labels next tape bound more limit N p s log dst c : Term n) :
    Proof Δ (.eq (.binary test c (params labels next tape bound more limit N p s log dst))
      (.app (Test.code schema) (values labels next tape bound more limit N p s log dst c))) := by
  let ts := Path.binaryArgs c (params labels next tape bound more limit N p s log dst)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have b : Proof Δ (.eq (.app (.proj 1) ts) (params labels next tape bound more limit N p s log dst)) := .equation (.proj 1 ts)
  have z := Path.Copy.R b
  have env := L z
  have tail := Path.Copy.R env
  refine Proof.replaceArgs (f := Test.code schema) (xs := argumentTerms ts fields)
    (ys := values labels next tape bound more limit N p s log dst c) (.equation (.comp _ fields ts)) ?_
  have cfg := L (L b)
  have prev := L (Path.Copy.R (L b))
  have dst := Path.Copy.R (Path.Copy.R (L b))
  exact consEq (L cfg) (consEq (Path.Copy.R cfg) (consEq (L prev) (consEq (Path.Copy.R prev)
    (consEq (L dst) (consEq (Path.Copy.R dst) (consEq (L env) (consEq (L tail)
    (consEq (L (Path.Copy.R tail)) (consEq (Path.Copy.R (Path.Copy.R tail))
      (consEq (Path.Copy.R z) (consEq a (fun j => Fin.elim0 j))))))))))))

def earlier (ih : Proof Δ (below labels next tape bound more limit N p s log dst i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c))) (old : Proof Δ (valid N p s log y f x c))
    (sync : Proof Δ (ready labels tape bound limit s c)) (ok : Proof Δ (TreeCheck.ok labels s c)) :
    Proof Δ (Tree.ok next more limit dst c) := by
  have law := (Test.correct _ free).take
    ((testEq labels next tape bound more limit N p s log dst c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at law
  exact .impElim law (.conjIntro (canonical old) (.conjIntro sync ok))


end Seal.Keep
end Ledger
end Depth
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
