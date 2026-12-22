import TimeTravelZF.CertificateSessionMinimumSeedProposalRelated
import TimeTravelZF.TripAgreementProofTreePathCopyInduction
import TimeTravelZF.TripAgreementProofTreePathRetainAssembly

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

namespace Related
open Cert.Vault.Correspondence (agreement)
open ObjectWalk
set_option maxRecDepth 6500
set_option maxHeartbeats 800000

variable {key H out : Term n} {op : Change}

open Depth
open Check (inspection deep)
structure Policy (op : Change) (D : Check) where
  read : ∀ {n : Nat} {Δ : List (Formula n)} {N p s log y g x c key : Term n},
    Proof Δ (valid N p s log y g x c) → Proof Δ (D.ok key s c) →
      Proof Δ (D.childrenAt key s g (lhs c) (rhs c))
  make : ∀ {n : Nat} {Δ : List (Formula n)}
    {N p s log y g x c key t h v f a b : Term n},
    Proof Δ (link op.code t h v f y g) → Proof Δ (valid N p s log y g x c) →
    Proof Δ (D.ok key s c) → Proof Δ (D.childrenAt key s f a b) →
      Proof Δ (D.ok key s (node (header f x v (pointer c)) a b))

def inspectProof : Policy op inspection where
  read tree chk := .conjRight (Inspect.read tree chk)
  make dir tree chk kids :=
    Inspect.make _ _ (.conjIntro
      (Atomic.change (Signature.reverse (op.compatibleAt dir)) (.conjLeft (Inspect.read tree chk))) kids)

def truth (dir : Proof Δ (link op.code t h v f y g)) (old : Proof Δ (Truth.entry y g x)) :
    Proof Δ (Truth.entry v f x) := by
  have link := op.numbers dir
  refine .conjIntro (Truth.change link (.conjLeft old)) (.impIntro ?_)
  let A := Formula.eq (hd f) (.numeral 11)
  have tag := (PRA.under A (op.tagAt dir)).eqTrans assumeEq
  exact Truth.moveBody (PRA.under A link) (.refl _)
    (.impElim (PRA.under A (.conjRight old)) tag)

def deepProof : Policy op deep where
  read tree chk := .conjRight (Deep.read tree chk)
  make dir tree chk kids :=
    Deep.make _ _ (.conjIntro (truth dir (.conjLeft (Deep.read tree chk))) kids)

namespace AuxCheck
section
variable {D : Check}
open ObjectWalk
def rule (D : Check) (op : Change) (H d i N p s log key t v f x c h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (link op.code t h v f y g)
    (.imp (valid N p s log y g x c) (.imp (D.ok key s c) (D.ok key s out))))

def vals (H d i N p s log key t v f x c h m y g out : Term n) : Fin 18 → Term n :=
  Fin.cases H (Fin.cases d (Fin.cases i (Fin.cases N (Fin.cases p (Fin.cases s (Fin.cases log (Fin.cases key (Fin.cases t (Fin.cases v (Fin.cases f (Fin.cases x (Fin.cases c (Fin.cases h (Fin.cases m (Fin.cases y (Fin.cases g (Fin.cases out Fin.elim0)))))))))))))))))
def schema (D : Check) (op : Change) : Formula 18 := rule D op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)

theorem free (D : Check) (op : Change) : QuantifierFree (schema D op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 1600000 in
theorem inst (D : Check) (op : Change) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema D op).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule D op H d i N p s log key t v f x c h m y g out := by
  unfold schema rule Check.ok Check.params
  cases D.layout <;> simp only [allowed,Path.limit,Path.depth,Internal.lower,link,
    valid,child,ProofTree.stamp,header,pointer,details,node,value,config,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst] <;> rfl

end
section
variable {D : Check}

variable {D : Check}
def test (D : Check) (op : Change) : Program 2 := .comp (Test.code (schema D op)) selectors

set_option maxHeartbeats 1200000 in
def testEq (D : Check) (op : Change) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test D op) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema D op)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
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
  refine Proof.replaceArgs (f := Test.code (schema D op)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq Log (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test D op) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule D op H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst D op]
  exact (Test.correct _ (free D op)).take ((testEq D op _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule D op H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test D op) H (context N p s log key r) d i) := by
  rw [← inst D op] at h₀
  exact (testEq D op _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free D op)).give h₀)

structure Frame (D : Check) (op : Change) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  policy : Policy op D
  ih : Proof Δ (below (test D op) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

variable (F : Frame D op Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame D op (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨F.policy,PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame D op Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.policy,F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (link op.code t h₁ v₁ f₁ y₁ g₁))
    (old : Proof Δ (valid N p s log y₁ g₁ x₁ c₁)) (chk : Proof Δ (D.ok key s c₁)) :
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
variable {D : Check}
def atPair (F : Frame D op Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input op N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have pairOK := Proof.impElim (Proof.conjLeft (F.policy.read (Proof.conjRight old) chk)) (headEq _ _)
  have lt := smallerChildren (Proof.conjRight old)
  have both := op.both (Proof.conjLeft old) (headEq _ _)
  have kids := ProofTree.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (Related.recode (ObjectWalk.leftEq _ _) (ObjectWalk.leftEq _ _) (.conjLeft both))
    (ProofTree.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids))) (.conjLeft pairOK)
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (Related.recode (ObjectWalk.rightEq _ _) (ObjectWalk.rightEq _ _) (.conjRight both))
    (ProofTree.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids))) (.conjRight pairOK)
  exact F.finish (paired (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro L B)))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def atObject (F : Frame D op Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input op N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := ProofTree.object (Proof.conjRight old)
  have dir := op.object (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (Related.recode (tailEq _ _) (tailEq _ _) dir) (.conjRight (.conjRight kids))
    (.impElim (.conjLeft (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (obj (headEq _ _) _ _)
    (F.policy.make (.conjLeft old) (.conjRight old) chk
      (.conjIntro (inactive (by decide))
        (.conjIntro (.impIntro (PRA.under _ B)) (inactive (by decide)))))

def atNumber (F : Frame D op Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input op N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (D.ok key s (output H d i r)) := by
  have kids := ProofTree.number (Proof.conjRight old)
  have dir := op.number (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (Related.recode (tailEq _ _) (tailEq _ _) dir) (.conjRight kids)
    (.impElim (.conjRight (.conjRight (F.policy.read (.conjRight old) chk))) (headEq _ _))
  exact F.finish (num (headEq _ _) _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (inactive (by decide))
      (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ B)))))

def atLeaf (F : Frame D op Δ H r d i N p s log key t v f x c h m y g)
    (chk : Proof Δ (D.ok key s c))
    (old : Proof Δ (input op N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (D.ok key s (output H d i r)) :=
  F.finish (terminal stop _ _) (F.policy.make (.conjLeft old) (.conjRight old) chk
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (.conjLeft (.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (.conjRight (.conjRight stop))) assumeEq))))))

end
section
variable {D : Check}
variable (F : Frame D op Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input op N p s log t v f x c h y g))
    (chk : Proof Δ (D.ok key s c))
include F old chk

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : Frame D op Δ H r d i N p s log key t v a x c h m y b →
      Proof Δ (D.ok key s c) → Proof Δ (input op N p s log t v a x c h y b) →
      Proof Δ (D.ok key s (output H d i r))) :
    Proof Δ (D.ok key s (output H d i r)) :=
  (step (F.recode ef eg) chk
    (.conjIntro (Related.recode ef eg (.conjLeft old))
      (ProofTree.relabel (.refl _) eg (.refl _) (.conjRight old))))

def dispatch : Proof Δ (D.ok key s (output H d i r)) := by
  have tag := op.tagAt (Proof.conjLeft old)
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
variable {D : Check}

def prove (P : Policy op D)
    (ih : Proof Δ (below (test D op) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test D op) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := link op.code t h v f y g
  let C := valid N p s log y g x c
  let E := D.ok key s c
  have F : Frame D op (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨P,PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (.impIntro (dispatch (F.under E)
    (.conjIntro (.logical (.premise (.succ (.succ .zero)))) (.logical (.premise (.succ .zero))))
    (.logical (.premise .zero)))))))

def inductionStep (P : Policy op D) : Step (test D op) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test D op))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test D op) (.refl _) e).eqTrans (prove P previous (Copy.unpack _))

def preserve (P : Policy op D) (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (D.ok key s c)) :
    Proof Δ (D.ok key s (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep P) c (context N p s log key r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim (.impElim law (root c)) dir) old) chk

def inspection (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Depth.Inspect.ok s c)) :
    Proof Δ (Depth.Inspect.ok s (rebuild t v f x c h y g)) :=
  preserve (key := .zero) inspectProof dir old chk

def deep (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Depth.Deep.ok c)) :
    Proof Δ (Depth.Deep.ok (rebuild t v f x c h y g)) :=
  preserve (key := .zero) deepProof dir old chk

end
end AuxCheck

open Depth Depth.Ledger Annotation
variable {labels tape bound : Term n}

def facts (dir : Proof Δ (link op.code k t v f y g))
    (old : Proof Δ (Facts.entry labels s y g x)) :
    Proof Δ (Facts.entry labels s v f x) := by
  have tag := op.tagAt dir
  have prior := Proof.conjRight old
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_)
    (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))))
  · let P := Formula.eq (hd f) (.numeral 0)
    have e := op.pairPoints (idx := 0) (PRA.under P dir) (by decide) assumeEq
    exact Facts.changeEq (.conjLeft e) (.conjRight e)
      (.impElim (PRA.under P (.conjLeft old)) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 1)
    have e := op.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft prior)) ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ (.conjRight e)) (.conjLeft top))
      (Facts.changeMember (.conjLeft e) (.conjRight e) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 3)
    have e := op.single (idx := 3) (PRA.under P dir) (by decide) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight prior)))
      ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      ((Proof.conjLeft (reflex s e)).symmEq.eqTrans (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 4)
    have e := op.single (idx := 4) (PRA.under P dir) (by decide) (by decide) assumeEq
    have top := Proof.impElim (PRA.under P (Proof.conjLeft (Proof.conjRight (Proof.conjRight prior))))
      ((PRA.under P tag).eqTrans assumeEq)
    exact .conjIntro (replaceBound (.refl _) (mapOne .succ e) (.conjLeft top))
      (moveTag (reflex s e) (.conjRight top))
  · let P := Formula.eq (hd f) (.numeral 5)
    have e := op.rowPoint (PRA.under P dir) assumeEq
    exact Subject.change e (.refl _) (tailEqOf (tailEqOf (PRA.under P (op.numbers dir))))
      (.impElim (PRA.under P (.conjRight (.conjRight (.conjRight prior))))
        ((PRA.under P tag).eqTrans assumeEq))

def physicalEntry (dir : Proof Δ (link op.code k t v f y g))
    (old : Proof Δ (Physical.atFrame s y g)) : Proof Δ (Physical.atFrame s v f) := by
  have tag := op.tagAt dir
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) (.numeral 0)
    have e := op.pairPoints (idx := 0) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjLeft h) ((PRA.under P tag).eqTrans assumeEq)
  · let P := Formula.eq (hd f) (.numeral 1)
    have e := op.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjLeft (.conjRight h)) ((PRA.under P tag).eqTrans assumeEq)
  · let P := Formula.eq (hd f) (.numeral 2)
    have e := op.pairPoints (idx := 2) (PRA.under P dir) (by decide) assumeEq
    have h := Physical.reindex (Proof.conjLeft e) (Proof.conjRight e) (PRA.under P old)
    exact .impElim (.conjRight (.conjRight h)) ((PRA.under P tag).eqTrans assumeEq)

def ledger : Check := ⟨TreeCheck.step,.labels⟩
def physical : Check := ⟨Physical.step,.board⟩

def ledgerProof : Policy op ledger where
  read tree chk := .conjRight (TreeCheck.read tree chk)
  make dir tree chk kids :=
    TreeCheck.make _ _ (.conjIntro (facts dir (.conjLeft (TreeCheck.read tree chk))) kids)

def physicalProof : Policy op physical where
  read tree chk := .conjRight (Physical.read tree chk)
  make dir tree chk kids :=
    Physical.make _ _ (.conjIntro (physicalEntry dir (.conjLeft (Physical.read tree chk))) kids)

open Depth Depth.Ledger Annotation
variable {labels tape bound : Term n}

open Seal

def geometryEntry (dir : Proof Δ (link op.code k t v f y g))
    (old : Proof Δ (Geometry.entry labels s y g x)) :
    Proof Δ (Geometry.entry labels s v f x) := by
  have tag := op.tagAt dir
  refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
  · let P := Formula.eq (hd f) .one
    have e := op.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
    exact Geometry.change (.conjLeft e) (.conjRight e) (.refl _)
      (.impElim (PRA.under P (.conjLeft old)) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 4)
    have e := op.single (idx := 4) (PRA.under P dir) (by decide) (by decide) assumeEq
    exact TriggerDraw.shiftEdge (.refl _) e
      (.impElim (PRA.under P (.conjLeft (.conjRight old))) ((PRA.under P tag).eqTrans assumeEq))
  · let P := Formula.eq (hd f) (.numeral 5)
    have e := op.rowPoint (PRA.under P dir) assumeEq
    exact TraceOrder.reindex (.refl _) e
      (.impElim (PRA.under P (.conjRight (.conjRight old))) ((PRA.under P tag).eqTrans assumeEq))

def sealEntry (dir : Proof Δ (link op.code k t v f y g))
    (old : Proof Δ (Seal.entry labels tape bound s y g x)) :
    Proof Δ (Seal.entry labels tape bound s v f x) := by
  let P := Formula.eq (hd f) .one
  refine .impIntro ?_
  have e := op.pairPoints (idx := 1) (PRA.under P dir) (by decide) assumeEq
  have pt := mapTwo getDefault (Proof.refl (dots s)) (Proof.conjRight e)
  have flag := mapOne .leftCode pt
  have name := mapTwo getDefault (Proof.refl labels) (mapOne .leftCode (mapOne .rightCode pt))
  have tag := (PRA.under P (op.tagAt dir)).eqTrans assumeEq
  refine Seal.mapAt flag name (.impElim (PRA.under P old) tag) ?_
  intro A B data
  exact Seal.reindex (PRA.under A (PRA.under B (Proof.conjLeft e)))
    (PRA.under A (PRA.under B (Proof.conjRight e))) (.refl _) data

def geometry : Check := ⟨Geometry.step,.labels⟩
def sealCheck : Check := ⟨Seal.Tree.step,.seal⟩

def geometryProof : Policy op geometry where
  read tree chk := .conjRight (Geometry.read tree chk)
  make dir tree chk kids :=
    Geometry.make _ _ (.conjIntro (geometryEntry dir (.conjLeft (Geometry.read tree chk))) kids)

def regroup (key s c : Term n) :
    Proof Δ (.eq (Seal.Tree.value (fst (fst key)) (snd (fst key)) (snd key) s c)
      (.binary (paramCourse sealCheck.step) c (sealCheck.params key s))) :=
  mapTwo (paramCourse Seal.Tree.step) (.refl _) (mapTwo .pairCode (allPairs (fst key)) (.refl _))

def sealProof : Policy op sealCheck where
  read := by
    intro n Γ N p s log y g x c key tree chk
    have raw := Proof.conjRight (Seal.Tree.read tree ((regroup key s c).eqTrans chk))
    have l := (regroup (Δ := Γ) key s (lhs c)).symmEq
    have r := (regroup (Δ := Γ) key s (rhs c)).symmEq
    refine .conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_))
    · have h := Proof.impElim (PRA.under (.eq (hd g) (.numeral 9)) (.conjLeft raw)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft h)) ((PRA.under _ r).eqTrans (.conjRight h))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight raw))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight raw))) assumeEq)
  make := by
    intro n Γ N p s log y g x c key k t v f a b dir tree chk kids
    have h := Proof.conjLeft (Seal.Tree.read tree ((regroup key s c).eqTrans chk))
    have l := regroup (Δ := Γ) key s a
    have r := regroup (Δ := Γ) key s b
    refine (regroup _ _ _).symmEq.eqTrans (Seal.Tree.make _ _ (.conjIntro (sealEntry dir h)
      (.conjIntro (.impIntro ?_) (.conjIntro (.impIntro ?_) (.impIntro ?_)))))
    · have both := Proof.impElim (PRA.under (.eq (hd f) (.numeral 9)) (.conjLeft kids)) assumeEq
      exact .conjIntro ((PRA.under _ l).eqTrans (.conjLeft both)) ((PRA.under _ r).eqTrans (.conjRight both))
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjLeft (.conjRight kids))) assumeEq)
    · exact (PRA.under _ l).eqTrans (.impElim (PRA.under _ (.conjRight (.conjRight kids))) assumeEq)

def sealAt (labels tape bound s c : Term n) :
    Proof Δ (.eq (.binary (paramCourse sealCheck.step) c (sealCheck.params (pair (pair labels tape) bound) s))
      (Seal.Tree.value labels tape bound s c)) :=
  mapTwo (paramCourse Seal.Tree.step) (.refl _) (mapTwo .pairCode (pairFields.left _ _)
    (mapTwo .pairCode (pairFields.right _ _) (.refl _)))

def preserveSeal (dir : Proof Δ (link op.code k t v f y g))
    (old : Proof Δ (valid N p s log y g x c)) (chk : Proof Δ (Seal.Tree.ok labels tape bound s c)) :
    Proof Δ (Seal.Tree.ok labels tape bound s (rebuild k v f x c t y g)) :=
  (sealAt labels tape bound s _).symmEq.eqTrans
    (AuxCheck.preserve (key := pair (pair labels tape) bound) sealProof dir old
      ((sealAt labels tape bound s c).eqTrans chk))

end Related
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
