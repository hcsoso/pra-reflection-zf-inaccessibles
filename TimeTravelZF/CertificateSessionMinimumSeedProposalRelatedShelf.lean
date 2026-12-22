import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedGuard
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

/-- The shelf rule additionally checks preservation of object addresses
inside a negative formula, where the tree traversal stops. -/
structure Shift extends Change where
  moveJoint : ∀ {n : Nat} {Δ : List (Formula n)} {t h v f y g a s m : Term n},
    Proof Δ (link code t h v f y g) → Proof Δ (Joint.valid a g s m (Env.obj y)) →
      Proof Δ (Joint.valid a f s m (Env.obj v))

namespace ShelfMap
open TimeTravelZF.Inaccessible.Deduction.Permanent
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy
open RebuildRows ObjectWalk Occurrence
open Track.Batch (changeRight)
open PhysicalReturn (unpackTree restoreTreeAt replaceHead)
variable {op : Shift} {k : Nat} {key H out : Term n}

/-- A denial changes its receiving interface. Its source, proof value,
log reference, and credit all stay fixed. -/
def transportRow {table bound : Term n} (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (Inputs.row (Nested.test k)
      (Nested.config N table p b s log bound y (Env.obj y)) g x z)) :
    Proof Δ (Inputs.row (Nested.test k) (Nested.config N table p b s log bound v (Env.obj v)) f x z) := by
  let P := Formula.eq (hd f) (.numeral 8)
  have tag : Proof (P :: Δ) P := assumeEq
  have src := Nested.take (PRA.under P old)
  have D := PRA.under P dir
  have before := (op.toChange.tagAt D).eqTrans tag
  have prior := Proof.impElim (ByTable.take (Proof.conjLeft src)) before
  have body := Proof.conjRight (Proof.conjRight (Proof.conjRight prior))
  have whole := changeRight (Archive.tagShape before).symmEq (ObjectWalk.Reverse.negate body)
  have moved := Joint.neg (changeRight (Archive.tagShape tag) (op.moveJoint D whole))
  exact Nested.give (.conjIntro (ByTable.give (.impIntro
    (TableLift.changeBody (op.toChange.compatibleAt D) (op.toChange.numbers D) tag prior moved)))
    (.impIntro (.impElim (.conjRight src) before)))

def finishLeaf (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (Parametric.valid (Nested.test k) N p s log y g x c))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v f x
      (node (header f x v (pointer c)) .zero .zero)) := by
  have data := transportRow dir (Parametric.active (unpackTree old))
  exact restoreTreeAt (Parametric.make (.conjIntro data
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq)))))))


section
def rule (k : Nat) (op : Shift) (H d i N p s log _key t v f x c h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (link op.code t h v f y g)
    (.imp (Parametric.valid (Nested.test k) N p s log y g x c) (Parametric.valid (Nested.test k) N p s log v f x out)))

def schema (k : Nat) (op : Shift) : Formula 18 := rule k op (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)


theorem free (k : Nat) (op : Shift) : QuantifierFree (schema k op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _

set_option maxHeartbeats 1600000 in
theorem inst (k : Nat) (op : Shift) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema k op).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule k op H d i N p s log key t v f x c h m y g out := by
  simp only [schema,rule,allowed,Path.limit,Path.depth,Internal.lower,link,
    Parametric.valid,child,ProofTree.stamp,header,pointer,details,node,Parametric.value,config,
    lhs,rhs,hd,tl,pair,snd,Formula.subst,Term.subst_binary,Term.subst_unary,
    Term.subst_one,Term.subst] <;> rfl
end


section
def test (k : Nat) (op : Shift) : Program 2 := .comp (Test.code (schema k op)) selectors

set_option maxHeartbeats 1200000 in
def testEq (k : Nat) (op : Shift) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test k op) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema k op)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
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
  have D := R (L (R z))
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
  refine Proof.replaceArgs (f := Test.code (schema k op)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq D (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test k op) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule k op H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst k op]
  exact (Test.correct _ (free k op)).take ((testEq k op _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule k op H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test k op) H (context N p s log key r) d i) := by
  rw [← inst k op] at h₀
  exact (testEq k op _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free k op)).give h₀)
end


section
structure Frame (k : Nat) (op : Shift) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  ih : Proof Δ (below (test k op) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

def input (k : Nat) (op : Shift) (N p s log t v f x c h y g : Term n) :=
  Formula.conj (link op.code t h v f y g) (Parametric.valid (Nested.test k) N p s log y g x c)

variable (F : Frame k op Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame k op (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame k op Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (link op.code t h₁ v₁ f₁ y₁ g₁))
    (old : Proof Δ (Parametric.valid (Nested.test k) N p s log y₁ g₁ x₁ c₁)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v₁ f₁ x₁ (readAt H d i r j)) := by
  have law := extract (childQuery F.ih F.fits lt bit) e
  exact Parametric.changeCert (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim law (down F.fits lt bit)) dir) old)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (node (header f x v (pointer c)) a b))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (output H d i r)) :=
  Parametric.changeCert ((runEq branch assemble i d H r).eqTrans (deliver F.eq kids)) ok
end


section
def atPair (F : Frame k op Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (input k op N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v (joinCode 9 a b) x (output H d i r)) := by
  have lt := PhysicalReturn.smallerChildren (Proof.conjRight old)
  have both := op.toChange.both (Proof.conjLeft old) (headEq _ _)
  have kids := Parametric.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (Related.recode (ObjectWalk.leftEq _ _) (ObjectWalk.leftEq _ _) (.conjLeft both))
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (Related.recode (ObjectWalk.rightEq _ _) (ObjectWalk.rightEq _ _) (.conjRight both))
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
  exact F.finish (paired (headEq _ _) _ _) (replaceHead (.conjLeft kids) (Nested.combine _ (unpackTree L) (unpackTree B)))

def atObject (F : Frame k op Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (input k op N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v (tagTerm 10 f) x (output H d i r)) := by
  have kids := Parametric.object (Proof.conjRight old)
  have dir := op.toChange.object (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (PhysicalReturn.smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) (Related.recode (tailEq _ _) (tailEq _ _) dir) (.conjRight (.conjRight kids))
  exact F.finish (obj (headEq _ _) _ _)
    (replaceHead (.conjLeft kids) (Nested.packObject _ _ (.conjLeft (.conjRight kids)) (unpackTree B)))

def atNumber (F : Frame k op Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (input k op N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v (tagTerm 11 f) x (output H d i r)) := by
  have kids := Parametric.number (Proof.conjRight old)
  have dir := op.toChange.number (Proof.conjLeft old) (lhs x) (headEq _ _)
  have B := F.child (.conjLeft (PhysicalReturn.smallerChildren (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) (Related.recode (tailEq _ _) (tailEq _ _) dir) (.conjRight kids)
  exact F.finish (num (headEq _ _) _ _) (replaceHead (.conjLeft kids) (Nested.packNumber _ _ (unpackTree B)))

def atLeaf (F : Frame k op Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k op N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (output H d i r)) :=
  F.finish (terminal stop _ _) (finishLeaf (.conjLeft old) (.conjRight old) stop)
end


section
variable (F : Frame k op Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k op N p s log t v f x c h y g))
include F old

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : Frame k op Δ H r d i N p s log key t v a x c h m y b →
      Proof Δ (input k op N p s log t v a x c h y b) →
      Proof Δ (Parametric.valid (Nested.test k) N p s log v a x (output H d i r))) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (output H d i r)) :=
  Parametric.relabel (.refl _) ef.symmEq (.refl _) (step (F.recode ef eg)
    (.conjIntro (Related.recode ef eg (.conjLeft old))
      (Parametric.relabel (.refl _) eg (.refl _) (.conjRight old))))

def dispatch : Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (output H d i r)) := by
  have tag := op.toChange.tagAt (Proof.conjLeft old)
  let A := Formula.eq (hd f) (.numeral 9)
  let B := Formula.eq (hd f) (.numeral 10)
  let C := Formula.eq (hd f) (.numeral 11)
  refine casesOf (P := A) (Q := A.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (A :: Δ) A := assumeEq
    exact specialize (F.under _) (PRA.under _ old) (Cert.exposePair e)
      (Cert.exposePair ((PRA.under _ tag).eqTrans e)) atPair
  have f1 := F.under A.neg
  have o1 := PRA.under A.neg old
  have t1 := PRA.under A.neg tag
  refine casesOf (P := B) (Q := B.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (B :: A.neg :: Δ) B := assumeEq
    exact specialize (f1.under _) (PRA.under _ o1) (Cert.Vault.Dynamic.reveal (j := 9) e)
      (Cert.Vault.Dynamic.reveal (j := 9) ((PRA.under _ t1).eqTrans e)) atObject
  have f2 := f1.under B.neg
  have o2 := PRA.under B.neg o1
  have t2 := PRA.under B.neg t1
  refine casesOf (P := C) (Q := C.neg) (.impIntro (.logical (.premise .zero))) ?_ ?_
  · have e : Proof (C :: B.neg :: A.neg :: Δ) C := assumeEq
    exact specialize (f2.under _) (PRA.under _ o2) (Cert.Vault.Dynamic.reveal (j := 10) e)
      (Cert.Vault.Dynamic.reveal (j := 10) ((PRA.under _ t2).eqTrans e)) atNumber
  exact atLeaf (f2.under _) (PRA.under _ o2)
    (.conjIntro (.logical (.premise (.succ (.succ .zero))))
      (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero))))
end


section
def prove (ih : Proof Δ (below (test k op) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test k op) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := link op.code t h v f y g
  let C := Parametric.valid (Nested.test k) N p s log y g x c
  have F : Frame k op (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def inductionStep (k : Nat) (op : Shift) : Step (test k op) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test k op))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test k op) (.refl _) e).eqTrans (prove previous (Copy.unpack _))

/-- The induction is on numerical path addresses in PRA. No external
well-formedness hypothesis on the proof code is needed. -/
def rebuildValid (dir : Proof Δ (link op.code t h v f y g))
    (old : Proof Δ (Parametric.valid (Nested.test k) N p s log y g x c)) :
    Proof Δ (Parametric.valid (Nested.test k) N p s log v f x (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep k op) c (context N p s log .zero r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim law (root c)) dir) old

end
end ShelfMap

end Related
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
