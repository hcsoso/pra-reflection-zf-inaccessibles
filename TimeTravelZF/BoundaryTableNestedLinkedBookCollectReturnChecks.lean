import TimeTravelZF.BoundaryTableNestedLinkedBookCollectGuarded
import TimeTravelZF.BoundaryTableNestedPathInduction
import TimeTravelZF.TripAgreementProofTreePathRetainAuxInduction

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
namespace Path
open PairRange

namespace Retain

open RebuildRows
variable {key H out : Term n}

namespace ReturnChecks
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation recode tagEq pairRelation objectRelation numberRelation)
open Depth
open Depth.Ledger

def aligned (s y v g f : Term n) :=
  Formula.conj (Formula.conj (Floyd.physical s) (Color.coherent s)) (relation s y v g f)

def recodeAt (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (old : Proof Δ (aligned s y v g f)) : Proof Δ (aligned s y v b a) :=
  .conjIntro (.conjLeft old) (recode ef eg (.conjRight old))

variable {D : Check} {ρ : Program 2}

def smaller (old : Proof Δ (Parametric.valid ρ N p s log y g x c)) :
    Proof Δ (.conj (Internal.lower c (.unary .succ (lhs c)))
      (Internal.lower c (.unary .succ (rhs c)))) := by
  have e := Proof.conjLeft old
  exact .conjIntro (replaceBound e.symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound e.symmEq (.refl _) (rightSmaller _ _ _))

structure Preserved (ρ : Program 2) (D : Check) where
  read : ∀ {n : Nat} {Δ : List (Formula n)} {N p s log y g x c key : Term n},
    Proof Δ (Parametric.valid ρ N p s log y g x c) → Proof Δ (D.ok key s c) →
      Proof Δ (D.childrenAt key s g (lhs c) (rhs c))
  make : ∀ {n : Nat} {Δ : List (Formula n)}
    {N p s log y g x c key v f a b : Term n},
    Proof Δ (aligned s y v g f) → Proof Δ (Parametric.valid ρ N p s log y g x c) →
    Proof Δ (D.ok key s c) → Proof Δ (D.childrenAt key s f a b) →
      Proof Δ (D.ok key s (node (header f x v (pointer c)) a b))

def input (ρ : Program 2) (N p s log _t v f x c _h y g : Term n) :=
  Formula.conj (aligned s y v g f) (Parametric.valid ρ N p s log y g x c)

section

open ObjectWalk
def rule (ρ : Program 2) (D : Check) (H d i N p s log key _t v f x c _h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (aligned s y v g f)
    (.imp (Parametric.valid ρ N p s log y g x c) (.imp (D.ok key s c) (D.ok key s out))))

def vals (H d i N p s log key t v f x c h m y g out : Term n) : Fin 18 → Term n :=
  Fin.cases H (Fin.cases d (Fin.cases i (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases key (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g (Fin.cases out Fin.elim0)))))))))))))))))
def schema (ρ : Program 2) (D : Check) : Formula 18 := rule ρ D (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)


theorem free (ρ : Program 2) (D : Check) : QuantifierFree (schema ρ D) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 1600000 in
theorem inst (ρ : Program 2) (D : Check) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema ρ D).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule ρ D H d i N p s log key t v f x c h m y g out := by
  unfold schema rule Check.ok Check.params
  cases D.layout <;> simp only [allowed,Path.limit,Path.depth,Internal.lower,aligned,
    Floyd.physical,Floyd.boardClosed,Floyd.closed,Floyd.valid,Floyd.Symmetry.symmetric,
    Floyd.Action.valid,Color.coherent,Color.valid,Entries.allAt,Travel.Birth.count,
    Travel.Birth.below,Travel.Birth.diagram,Travel.graph,dots,size,relation,
    compatible,Links.shape,Denials.rank,Cert.Vault.Correspondence.agreement,Library.Partial.Walk.code,
    Joint.valid,Joint.inScope,Joint.mask,Joint.probe,Joint.dots2,Joint.edges,push,
    ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,Env.obj,Env.nums,
    Inputs.passes,bad,mapped,Parametric.valid,child,ProofTree.stamp,header,pointer,details,node,Parametric.value,config,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst] <;> rfl


end

section

def test (ρ : Program 2) (D : Check) : Program 2 := .comp (Test.code (schema ρ D)) selectors

set_option maxHeartbeats 1200000 in
def testEq (ρ : Program 2) (D : Check) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test ρ D) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema ρ D)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
  let ts := binaryArgs (pair i d) (pair H (context N p s log key r))
  have x0 : Proof Δ (.eq (.app (.proj 0) ts) (pair i d)) := .equation (.proj 0 ts)
  have x1 : Proof Δ (.eq (.app (.proj 1) ts) (pair H (context N p s log key r))) := .equation (.proj 1 ts)
  have cap := L x1
  have z := R x1
  have path := L x0
  have fuel := R x0
  have A := L (L z)
  have B := R (L z)
  have C := L (L (R z))
  have Log := R (L (R z))
  have K := L (R (R z))
  have seed := R (R (R z))
  have q := (binaryComp (paramCourse (decodeStep branch)) _ _ ts path seed).eqTrans e
  have aux := R (R (R q))
  have T := L (L q)
  have V := R (L q)
  have F := L (L (R q))
  have X := R (L (R q))
  have J := L (R (R q))
  have G := L (L aux)
  have M := R (L aux)
  have Y := L (R aux)
  have Z := R (R aux)
  have lim := binaryComp limitCode _ (constNat 2 1) ts cap
    (unaryComp .succ (.zero 2) ts (.equation (.zero ts)))
  have pos := binaryComp .pairCode _ _ ts path (binaryComp .add _ _ ts lim fuel)
  have O := binaryComp (paramCourse (foldStep branch assemble)) _ _ ts pos seed
  refine Proof.replaceArgs (f := Test.code (schema ρ D)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq Log (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test ρ D) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule ρ D H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst ρ D]
  exact (Test.correct _ (free ρ D)).take ((testEq ρ D _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule ρ D H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test ρ D) H (context N p s log key r) d i) := by
  rw [← inst ρ D] at h₀
  exact (testEq ρ D _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free ρ D)).give h₀)


end

section

structure Frame (ρ : Program 2) (D : Check) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  policy : Preserved ρ D
  ih : Proof Δ (below (test ρ D) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

variable (F : Frame ρ D Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame ρ D (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨F.policy,PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame ρ D Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.policy,F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (aligned s y₁ v₁ g₁ f₁))
    (old : Proof Δ (Parametric.valid ρ N p s log y₁ g₁ x₁ c₁)) (chk : Proof Δ (D.ok key s c₁)) :
    Proof Δ (D.ok key s (readAt H d i r j)) := by
  have law := extract (childQuery F.ih F.fits lt bit) e
  exact Check.change (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim (.impElim law (down F.fits lt bit)) dir) old) chk)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (D.ok key s (node (header f x v (pointer c)) a b))) :
    Proof Δ (D.ok key s (output H d i r)) :=
  Check.change ((runEq branch assemble i d H r).eqTrans (deliver F.eq kids)) ok


end

section

def atPair (F : Frame ρ D Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input ρ N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have pairOK := Proof.impElim (Proof.conjLeft (F.policy.read (Proof.conjRight old) chk)) (headEq _ _)
  have lt := smaller (Proof.conjRight old)
  have both := pairRelation (Proof.conjRight (Proof.conjLeft old))
  have kids := Parametric.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (.conjIntro (.conjLeft (.conjLeft old)) (.conjLeft both))
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids))) (.conjLeft pairOK)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (.conjIntro (.conjLeft (.conjLeft old)) (.conjRight both))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids))) (.conjRight pairOK)
  exact F.finish (paired (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro L B)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def atObject (F : Frame ρ D Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input ρ N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := Parametric.object (Proof.conjRight old)
  have dir := objectRelation (Proof.conjRight (Proof.conjLeft old)) (Proof.conjLeft (Proof.conjRight kids))
  have B := F.child (.conjLeft (smaller (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (.conjIntro (.conjLeft (.conjLeft old)) dir) (.conjRight (.conjRight kids))
    (.impElim (.conjLeft (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (obj (headEq _ _) _ _)
    (F.policy.make (.conjLeft old) (.conjRight old) chk
      (.conjIntro (inactive (by decide))
        (.conjIntro (.impIntro (PRA.under _ B)) (inactive (by decide)))))

def atNumber (F : Frame ρ D Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input ρ N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := Parametric.number (Proof.conjRight old)
  have dir := numberRelation (lhs x) (Proof.conjRight (Proof.conjLeft old))
  have B := F.child (.conjLeft (smaller (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (.conjIntro (.conjLeft (.conjLeft old)) dir) (.conjRight kids)
    (.impElim (.conjRight (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (num (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ B)))))

def atLeaf (F : Frame ρ D Δ H r d i N p s log key t v f x c h m y g)
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input ρ N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (D.ok key s (output H d i r)) :=
  F.finish (terminal stop _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))


end

section

variable (F : Frame ρ D Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input ρ N p s log t v f x c h y g))
    (chk : Proof Δ (D.ok key s c))
include F old chk

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : Frame ρ D Δ H r d i N p s log key t v a x c h m y b →
      Proof Δ (D.ok key s c) → Proof Δ (input ρ N p s log t v a x c h y b) →
      Proof Δ (D.ok key s (output H d i r))) :
    Proof Δ (D.ok key s (output H d i r)) :=
  (step (F.recode ef eg) chk
    (.conjIntro (recodeAt ef eg (.conjLeft old))
      (Parametric.relabel (.refl _) eg (.refl _) (.conjRight old))))

def dispatch : Proof Δ (D.ok key s (output H d i r)) := by
  have tag := tagEq (Proof.conjRight (Proof.conjLeft old))
  let A := Formula.eq (hd f) (.numeral 9)
  let B := Formula.eq (hd f) (.numeral 10)
  let C := Formula.eq (hd f) (.numeral 11)
  refine casesOf (P := A) (Q := A.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (A :: Δ) A := assumeEq
    exact specialize (F.under _) (PRA.under _ old) (PRA.under _ chk) (Cert.exposePair e)
      (Cert.exposePair ((PRA.under _ tag).eqTrans e)) atPair
  have f1 := F.under A.neg
  have o1 := PRA.under A.neg old
  have h1 := PRA.under A.neg chk
  have t1 := PRA.under A.neg tag
  refine casesOf (P := B) (Q := B.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (B :: A.neg :: Δ) B := assumeEq
    exact specialize (f1.under _) (PRA.under _ o1) (PRA.under _ h1) (Cert.Vault.Dynamic.reveal (j := 9) e)
      (Cert.Vault.Dynamic.reveal (j := 9) ((PRA.under _ t1).eqTrans e)) atObject
  have f2 := f1.under B.neg
  have o2 := PRA.under B.neg o1
  have h2 := PRA.under B.neg h1
  have t2 := PRA.under B.neg t1
  refine casesOf (P := C) (Q := C.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (C :: B.neg :: A.neg :: Δ) C := assumeEq
    exact specialize (f2.under _) (PRA.under _ o2) (PRA.under _ h2) (Cert.Vault.Dynamic.reveal (j := 10) e)
      (Cert.Vault.Dynamic.reveal (j := 10) ((PRA.under _ t2).eqTrans e)) atNumber
  exact atLeaf (f2.under _) (PRA.under _ h2) (PRA.under _ o2)
    (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))


end

section


def prove (P : Preserved ρ D)
    (ih : Proof Δ (below (test ρ D) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test ρ D) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := aligned s y v g f
  let C := Parametric.valid ρ N p s log y g x c
  let E := D.ok key s c
  have F : Frame ρ D (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨P,PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (.impIntro (dispatch (F.under E)
    (.conjIntro (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero)))))))

def inductionStep (P : Preserved ρ D) : Step (test ρ D) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test ρ D))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test ρ D) (.refl _) e).eqTrans (prove P previous (Copy.unpack _))

def preserve (P : Preserved ρ D) (dir : Proof Δ (aligned s y v g f))
    (old : Proof Δ (Parametric.valid ρ N p s log y g x c)) (chk : Proof Δ (D.ok key s c)) :
    Proof Δ (D.ok key s (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep P) c (context N p s log key r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim (.impElim law (root c)) dir) old) chk

end

end ReturnChecks

end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
