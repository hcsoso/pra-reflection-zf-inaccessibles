import TimeTravelZF.BoundaryTableNestedLinkedBookCollectServiceRoute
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
namespace Right
open ObjectWalk ObjectWalk.Joint
open Travel.Agreement.Occurrence
variable {ar : Term n}

open Lowering
open ProofTree.Move (form proofAt)
open ProofTree.Context (owner)
open Cert (header pointer details)
open ProofTree.Path (pick gap useLeft useRight)

namespace ArithmeticCopy
open Path.Copy (L R)


def read {ρ : Program 2} (old : Proof Δ (Parametric.valid ρ N p s log y f x c))
    (ok : Proof Δ (Deep.ok c)) :
    Proof Δ (Deep.check y f x (Deep.value (lhs c)) (Deep.value (rhs c))) := by
  have e := (mapTwo (paramCourse Deep.step) (Proof.conjLeft old).symmEq (.refl .zero)).eqTrans ok
  rw [← Deep.inst]
  exact (Test.correct _ Deep.free).take ((Deep.equation _ _ _ _ _ _).symmEq.eqTrans e)

def shift (k : Nat) (v z a b : Term n) (h : Proof Δ (Truth.entry y f x)) :
    Proof Δ (Truth.entry (moved k v y) f (copiedValue k v f x z a b)) := by
  have next := Truth.reframe (Proof.conjRight (projections k v y)).symmEq h
  refine .conjIntro (.conjLeft next) (.impIntro ?_)
  let P := Formula.eq (hd f) (.numeral 11)
  have tag : Proof (P :: Δ) P := assumeEq
  have e := Proof.conjLeft (Proof.conjRight (partsOf (numberValue k v x z a b tag)))
  exact Truth.moveBody (.refl _) e.symmEq (.impElim (PRA.under P (.conjRight next)) tag)

def law (k : Nat) (N table p b log bound v q c : Term n) :=
  Formula.imp (archived k N table p b log bound (owner c) (form c) (proofAt c) c)
    (.imp (Deep.ok c) (Deep.ok (run k v q c)))

def schema (k : Nat) : Formula 9 :=
  law k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)

def values (N table p b log bound v q c : Term n) : Fin 9 → Term n :=
  Fin.cases N (Fin.cases table (Fin.cases p (Fin.cases b (Fin.cases log (Fin.cases bound
    (Fin.cases v (Fin.cases q (Fin.cases c Fin.elim0))))))))

theorem free (k : Nat) : QuantifierFree (schema k) :=
  .imp (.conj (.eq _ _) (.eq _ _)) (.imp (.eq _ _) (.eq _ _))

set_option maxHeartbeats 1200000 in
theorem inst (k : Nat) (N table p b log bound v q c : Term n) :
    (schema k).subst (values N table p b log bound v q c) = law k N table p b log bound v q c := by
  simp only [schema,law,Deep.ok,Deep.value,archived,tree,Nested.world,Parametric.valid,child,ProofTree.stamp,
    Cert.header,Cert.pointer,details,TreeScan.node,Parametric.value,ProofTree.config,
    snapshot,archive,Prefix.Check.paged,Prefix.Check.body,Prefix.Check.entries,
    mapped,indices,width,parts,controls,owner,form,proofAt,run,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,
    Term.subst_unary,Term.subst_one,Term.subst_zero,Term.subst]
  rfl

def params (N table p b log bound v q : Term n) :=
  pair (ProofTree.config N table p b) (ProofTree.config log bound v q)

def fields : Arguments 2 9 :=
  let L := fun x : Program 2 => leftCode.apply₁ x
  let R := fun x : Program 2 => rightCode.apply₁ x
  let t := L (.proj 1)
  let s := R (.proj 1)
  .cons (L t) (.cons (L (R t)) (.cons (L (R (R t))) (.cons (R (R (R t)))
    (.cons (L s) (.cons (L (R s)) (.cons (L (R (R s))) (.cons (R (R (R s))) (.cons (.proj 0) .nil))))))))

def check (k : Nat) : Program 2 := .comp (Test.code (schema k)) fields

def below (k : Nat) (N table p b log bound v q i : Term n) :=
  Inputs.passes (check k) i (params N table p b log bound v q)

def checkEq (k : Nat) (N table p b log bound v q c : Term n) :
    Proof Δ (.eq (.binary (check k) c (params N table p b log bound v q))
      (.app (Test.code (schema k)) (values N table p b log bound v q c))) := by
  let ts := Path.binaryArgs c (params N table p b log bound v q)
  have a : Proof Δ (.eq (.app (.proj 0) ts) c) := .equation (.proj 0 ts)
  have e : Proof Δ (.eq (.app (.proj 1) ts) (params N table p b log bound v q)) := .equation (.proj 1 ts)
  have l := Path.Copy.L e
  have r := Path.Copy.R e
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts fields)
    (ys := values N table p b log bound v q c) (.equation (.comp _ fields ts)) ?_
  exact consEq (Path.Copy.L l) (consEq (Path.Copy.L (Path.Copy.R l)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R l))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R l)))
    (consEq (Path.Copy.L r) (consEq (Path.Copy.L (Path.Copy.R r)) (consEq (Path.Copy.L (Path.Copy.R (Path.Copy.R r))) (consEq (Path.Copy.R (Path.Copy.R (Path.Copy.R r)))
      (consEq a (fun j => Fin.elim0 j)))))))))

def earlier (ih : Proof Δ (below k N table p b log bound v q i))
    (lt : Proof Δ (Internal.lower i (.unary .succ c)))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (ok : Proof Δ (Deep.ok c)) : Proof Δ (Deep.ok (run k v q c)) := by
  have hit := (Test.correct _ (free k)).take
    ((checkEq k N table p b log bound v q c).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at hit
  exact .impElim (.impElim hit (Parametric.canonical old)) ok

def recertify (eq : Proof Δ (.eq c t)) (ok : Proof Δ (Deep.ok t)) : Proof Δ (Deep.ok c) :=
  (mapTwo (paramCourse Deep.step) eq (.refl .zero)).eqTrans ok

def advanceTree (ih : Proof Δ (below k N table p b log bound v q c))
    (old : Proof Δ (archived k N table p b log bound y f x c))
    (ok : Proof Δ (Deep.ok c)) : Proof Δ (Deep.ok (run k v q c)) := by
  have shape := Proof.conjLeft old
  have left := replaceBound shape.symmEq (.refl _) (leftSmaller _ _ _)
  have right := replaceBound shape.symmEq (.refl _) (rightSmaller _ _ _)
  have ops := Proof.conjRight (Parametric.read old)
  have facts := read old ok
  have kids := Proof.conjRight facts
  let A := run k v q (lhs c)
  let B := run k v q (rhs c)
  refine recertify (compute v q old) (Deep.make _ _ (.conjIntro
    (shift k v (Cert.pointer c) A B (.conjLeft facts)) (.conjIntro (.impIntro ?_)
      (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
  · let P := Formula.eq (hd f) (.numeral 9)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.conjRight (Proof.impElim (.conjLeft (PRA.under P ops)) tag)
    have chk := Proof.impElim (.conjLeft (PRA.under P kids)) tag
    have sel := Path.paired tag A B
    exact .conjIntro
      (recertify (.conjLeft sel) (earlier (PRA.under P ih) (PRA.under P left) (.conjLeft sub) (.conjLeft chk)))
      (recertify (.conjRight sel) (earlier (PRA.under P ih) (PRA.under P right) (.conjRight sub) (.conjRight chk)))
  · let P := Formula.eq (hd f) (.numeral 10)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.impElim (.conjLeft (.conjRight (PRA.under P ops))) tag
    have chk := Proof.impElim (.conjLeft (.conjRight (PRA.under P kids))) tag
    exact recertify (.conjLeft (Path.obj tag A B))
      (earlier (PRA.under P ih) (PRA.under P left) (.conjRight (.conjRight sub)) chk)
  · let P := Formula.eq (hd f) (.numeral 11)
    have tag : Proof (P :: Δ) P := assumeEq
    have sub := Proof.impElim (.conjRight (.conjRight (PRA.under P ops))) tag
    have chk := Proof.impElim (.conjRight (.conjRight (PRA.under P kids))) tag
    exact recertify (.conjLeft (Path.num tag A B))
      (earlier (PRA.under P ih) (PRA.under P left) (.conjRight sub) chk)

def advance (ih : Proof Δ (below k N table p b log bound v q i)) :
    Proof Δ (below k N table p b log bound v q (.unary .succ i)) := by
  let P := archived k N table p b log bound (owner i) (form i) (proofAt i) i
  let Q := Deep.ok i
  have src : Proof (P :: Δ) P := .logical (.premise .zero)
  have lawAt : Proof Δ (law k N table p b log bound v q i) :=
    .impIntro (.impIntro (advanceTree (PRA.under Q (PRA.under P ih)) (PRA.under Q src) assumeEq))
  rw [← inst] at lawAt
  exact (Inputs.yes ((checkEq _ _ _ _ _ _ _ _ _ _).eqTrans ((Test.correct _ (free k)).give lawAt))).eqTrans ih

def all (k : Nat) (N table p b log bound v q i : Term n) :
    Proof Δ (below k N table p b log bound v q i) := by
  let e := params N table p b log bound v q
  let A := Inputs.passes (check k) (.var 0) (rise e)
  have ok : Proof Δ (.all A) := by
    refine .induction A (.eq _ _) ?_ ?_
    · simp only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
        Term.subst_zero,dropRise,Term.subst,Fin.cases_zero]
      exact Inputs.empty (check k) e
    · simp only [A,Inputs.passes,bad,atSuccessor,Formula.subst,Term.subst_binary,
        Term.subst_zero,stepRise,Term.subst,Fin.cases_zero]
      have shift : rise e = params (rise N) (rise table) (rise p) (rise b) (rise log) (rise bound)
          (rise v) (rise q) := by
        simp only [e,params,ProofTree.config,pair,rise,Term.rename_binary]
      rw [shift]
      exact .impIntro (advance (i := .var 0) assumeEq)
  unfold below Inputs.passes bad
  simpa only [A,Inputs.passes,bad,Formula.instantiate,Formula.subst,Term.subst_binary,
    Term.subst_zero,dropRise,Term.subst,Fin.cases_zero] using Proof.allElim i ok

def copy (v q : Term n) (old : Proof Δ (archived k N table p b log bound y f x c))
    (ok : Proof Δ (Deep.ok c)) : Proof Δ (Deep.ok (run k v q c)) :=
  earlier (all k N table p b log bound v q (.unary .succ c)) (withinSelf _) old ok

end ArithmeticCopy
end Right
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
