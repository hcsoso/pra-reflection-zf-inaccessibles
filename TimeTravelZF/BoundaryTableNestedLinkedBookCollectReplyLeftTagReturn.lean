import TimeTravelZF.BoundaryTableNestedLinkedBookCollectReplyLeftLand

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}

namespace TreeScan.Travel.Agreement
open Script.Scan Grid Birth Anchor
variable {s N g h x y t a b c d i j r u v z m p l w f q : Term n}

namespace ProofTree
open Inputs Inputs.Archive Inputs.Archive.Links
open Cert (header pointer details)
open Track.Batch (baseAt testAt)
open Annotation (consEq)
variable {log : Term n}
namespace Path
open PairRange

namespace Retain

namespace TagReturn
open PhysicalReturn (eitherAt matchAt sameAt viaBoard viaEnv eitherTag eitherPair eitherObject eitherNumber eitherRecode)
open TimeTravelZF.Inaccessible.Deduction.Permanent.Merge.Reserve.History.Generate.Command.Launch.BankSeed.Numerals.Batch.Supply.Physical.Opening.Birth.OrdinaryCall.TableCopy.Nested.Restore (relation)
open ObjectWalk
open Depth.Ledger.Floyd (boardClosed)
variable {key H out : Term n}



/-- A supplementary packet check that only constrains denial pointers.
It does not inspect the caller environment or the address of the node. -/
structure Guard where
  op : Program 2
  positive : ∀ {n : Nat} {Δ : List (Formula n)} {j : Nat} {d f x z : Term n},
    j ≠ 8 → Proof Δ (Inputs.row op d (tagTerm j f) x z)
  change : ∀ {n : Nat} {Δ : List (Formula n)} {d e g f x z : Term n},
    Proof Δ (.eq (hd g) (hd f)) → Proof Δ (Inputs.row op d g x z) →
      Proof Δ (Inputs.row op e f x z)

variable {k : Guard}

def rule (k : Guard) (H d i N p s log _key _t v f x c _h _m y g out : Term n) :=
  Formula.imp (allowed H d i c) (.imp (eitherAt s y v g f)
    (.imp (Parametric.valid k.op N p s log y g x c) (Parametric.valid k.op N p s log v f x out)))

def schema (k : Guard) : Formula 18 := rule k (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10) (.var 11) (.var 12) (.var 13) (.var 14) (.var 15) (.var 16) (.var 17)


set_option maxHeartbeats 1000000 in
theorem free (k : Guard) : QuantifierFree (schema k) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _ | apply QuantifierFree.falsum

set_option maxHeartbeats 1600000 in
theorem inst (k : Guard) (H d i N p s log key t v f x c h m y g out : Term n) :
    (schema k).subst (vals H d i N p s log key t v f x c h m y g out) =
      rule k H d i N p s log key t v f x c h m y g out := by
  simp only [schema,rule,allowed,Path.limit,Path.depth,Internal.lower,eitherAt,PhysicalReturn.sameAt,Context.equalEnv,Formula.neg,matchAt,boardClosed,
    Depth.Ledger.Floyd.closed,Depth.Ledger.Floyd.valid,Inputs.passes,bad,Travel.Birth.count,
    Travel.Birth.below,Travel.Birth.diagram,Travel.graph,dots,size,relation,
    compatible,Links.shape,Denials.rank,Cert.Vault.Correspondence.agreement,Library.Partial.Walk.code,
    Joint.valid,Joint.inScope,Joint.mask,Joint.probe,Joint.dots2,Joint.edges,push,mapped,
    ObjectWalk.compare,ObjectWalk.check,ObjectWalk.addr,ObjectWalk.world,Env.obj,Env.nums,
    Parametric.valid,child,ProofTree.stamp,header,pointer,details,node,Parametric.value,config,
    lhs,rhs,hd,tl,pair,fst,snd,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst_zero,
    Term.subst_one,Term.subst]
  rfl

def test (k : Guard) : Program 2 := .comp (Test.code (schema k)) selectors

set_option maxHeartbeats 1200000 in
def testEq (k : Guard) (N p s log key H d : Term n)
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (.eq (.binary (test k) (pair i d) (pair H (context N p s log key r)))
      (.app (Test.code (schema k)) (vals H d i N p s log key t v f x c h m y g (output H d i r)))) := by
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
  refine Proof.replaceArgs (f := Test.code (schema k)) (xs := argumentTerms ts selectors)
    (ys := vals H d i N p s log key t v f x c h m y g (output H d i r))
    (.equation (.comp _ selectors ts)) ?_
  exact consEq cap (consEq fuel (consEq path (consEq A (consEq B (consEq C (consEq D (consEq K (
      consEq T (consEq V (consEq F (consEq X (consEq J (consEq G (consEq M (consEq Y (consEq Z (consEq O (fun j => Fin.elim0 j))))))))))))))))))

def extract (q : Proof Δ (query (test k) H (context N p s log key r) d i))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (rule k H d i N p s log key t v f x c h m y g (output H d i r)) := by
  rw [← inst k]
  exact (Test.correct _ (free k)).take ((testEq k _ _ _ _ _ _ _ e).symmEq.eqTrans q)

def submit (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g)))
    (h₀ : Proof Δ (rule k H d i N p s log key t v f x c h m y g (output H d i r))) :
    Proof Δ (query (test k) H (context N p s log key r) d i) := by
  rw [← inst k] at h₀
  exact (testEq k _ _ _ _ _ _ _ e).eqTrans ((Test.correct _ (free k)).give h₀)

section
structure Frame (k : Guard) (Δ : List (Formula n))
    (H r d i N p s log key t v f x c h m y g : Term n) where
  ih : Proof Δ (below (test k) H (context N p s log key r) (addr H d i))
  eq : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))
  fits : Proof Δ (allowed H d i c)

def readAt (H d i r j : Term n) := lookup branch assemble j (addr H d i) r

def input (k : Guard) (N p s log _t v f x c _h y g : Term n) :=
  Formula.conj (eitherAt s y v g f) (Parametric.valid k.op N p s log y g x c)

def smallerChildren (old : Proof Δ (Parametric.valid k.op N p s log y g x c)) :
    Proof Δ (.conj (Internal.lower c (.unary .succ (lhs c)))
      (Internal.lower c (.unary .succ (rhs c)))) := by
  have e := Proof.conjLeft old
  exact .conjIntro (replaceBound e.symmEq (.refl _) (leftSmaller _ _ _))
    (replaceBound e.symmEq (.refl _) (rightSmaller _ _ _))

variable (F : Frame k Δ H r d i N p s log key t v f x c h m y g)
include F

def Frame.under (A : Formula n) : Frame k (A :: Δ) H r d i N p s log key t v f x c h m y g :=
  ⟨PRA.under A F.ih,PRA.under A F.eq,PRA.under A F.fits⟩

def Frame.recode (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b)) :
    Frame k Δ H r d i N p s log key t v a x c h m y b :=
  ⟨F.ih,F.eq.eqTrans (relabelPack ef eg _ _ _ _ _ _ _),F.fits⟩

def Frame.child {v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁ : Term n}
    (lt : Proof Δ (Internal.lower c (.unary .succ c₁))) (bit : Proof Δ (Internal.lower .one j))
    (e : Proof Δ (.eq (request branch (push j i) r) (pack t v₁ f₁ x₁ c₁ h₁ m₁ y₁ g₁)))
    (dir : Proof Δ (eitherAt s y₁ v₁ g₁ f₁))
    (old : Proof Δ (Parametric.valid k.op N p s log y₁ g₁ x₁ c₁)) :
    Proof Δ (Parametric.valid k.op N p s log v₁ f₁ x₁ (readAt H d i r j)) := by
  have law := extract (childQuery F.ih F.fits lt bit) e
  exact Parametric.changeCert (readChild branch assemble r F.fits lt bit)
    (.impElim (.impElim (.impElim law (down F.fits lt bit)) dir) old)

def Frame.finish (kids : Proof Δ (children f (readAt H d i r .zero) (readAt H d i r .one) a b))
    (ok : Proof Δ (Parametric.valid k.op N p s log v f x (node (header f x v (pointer c)) a b))) :
    Proof Δ (Parametric.valid k.op N p s log v f x (output H d i r)) :=
  Parametric.changeCert ((runEq branch assemble i d H r).eqTrans (deliver F.eq kids)) ok
end

def replaceHead (eq : Proof Δ (.eq x w))
    (old : Proof Δ (Parametric.valid k.op N p s log y f w (node (header f w y z) a b))) :
    Proof Δ (Parametric.valid k.op N p s log y f x (node (header f x y z) a b)) := by
  have e := mapTwo .nodeCode (mapTwo .pairCode (Proof.refl f)
    (mapTwo .pairCode eq (Proof.refl (pair y z)))) (Proof.refl (pair a b))
  exact Parametric.changeCert e
    (Parametric.relabel (.refl _) (.refl _) eq.symmEq old)
def terminalTree (old : Proof Δ (input k N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid k.op N p s log v f x
      (node (header f x v (pointer c)) .zero .zero)) := by
  have rel := Proof.conjLeft old
  exact Parametric.make (.conjIntro (k.change (eitherTag rel) (Parametric.active (Proof.conjRight old)))
    (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft stop)) assumeEq)))
      (.conjIntro (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjLeft (Proof.conjRight stop))) assumeEq)))
        (.impIntro (.absurd (.impElim (PRA.under _ (Proof.conjRight (Proof.conjRight stop))) assumeEq))))))

def combine (z : Term n) (left : Proof Δ (Parametric.valid k.op N p s log y f x a))
    (right : Proof Δ (Parametric.valid k.op N p s log y g w b)) :
    let F := joinCode 9 f g
    let X := evidencePair x w
    Proof Δ (Parametric.valid k.op N p s log y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have L := Parametric.relabel (.refl _) (ProofTree.leftField 9 f g).symmEq (ProofTree.leftField 2 x w).symmEq left
  have R := Parametric.relabel (.refl _) (ProofTree.rightField 9 f g).symmEq (ProofTree.rightField 2 x w).symmEq right
  exact Parametric.make (.conjIntro (k.positive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 2 x w) (.conjIntro L R))))
      (.conjIntro (inactive (by decide)) (inactive (by decide)))))

def packObject (z b : Term n) (self : Proof Δ (Travel.Agreement.agrees s t t))
    (body : Proof Δ (Parametric.valid k.op N p s log (Env.extended false y t) f x a)) :
    let F := tagTerm 10 f
    let X := tagTerm 3 (pair t x)
    Proof Δ (Parametric.valid k.op N p s log y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 3 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame false) (.refl y) e) (tailEq (.numeral 10) f).symmEq
    (ProofTree.rightField 3 t x).symmEq body
  exact Parametric.make (.conjIntro (k.positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 3 t x)
      (.conjIntro (Occurrence.transport e e self) H)))) (inactive (by decide)))))


def packNumber (z b : Term n)
    (body : Proof Δ (Parametric.valid k.op N p s log (Env.extended true y t) f x a)) :
    let F := tagTerm 11 f
    let X := tagTerm 4 (pair t x)
    Proof Δ (Parametric.valid k.op N p s log y F X (TreeScan.node (Cert.header F X y z) a b)) := by
  have e := (ProofTree.leftField (Δ := Δ) 4 t x).symmEq
  have H := Parametric.relabel (mapTwo (extendFrame true) (.refl y) e) (tailEq (.numeral 11) f).symmEq
    (ProofTree.rightField 4 t x).symmEq body
  exact Parametric.make (.conjIntro (k.positive (by decide)) (.conjIntro (inactive (by decide))
    (.conjIntro (inactive (by decide)) (.impIntro (PRA.under _ (.conjIntro (ProofTree.rebuild 4 t x) H))))))

def atPair (F : Frame k Δ H r d i N p s log key t v (joinCode 9 a b) x c h m y (joinCode 9 f g))
    (old : Proof Δ (input k N p s log t v (joinCode 9 a b) x c h y (joinCode 9 f g))) :
    Proof Δ (Parametric.valid k.op N p s log v (joinCode 9 a b) x (output H d i r)) := by
  have lt := smallerChildren (k := k) (Proof.conjRight old)
  have both := eitherPair (Proof.conjLeft old)
  have kids := Parametric.split (Proof.conjRight old)
  have L := F.child (.conjLeft lt) (fitOfGap (zeroAdd _)) (toLeft F.eq)
    (.conjLeft both)
    (Parametric.relabel (.refl _) (pairFields.left _ _) (.refl _) (.conjLeft (.conjRight kids)))
  have B := F.child (.conjRight lt) (withinSelf _) (toRight F.eq)
    (.conjRight both)
    (Parametric.relabel (.refl _) (pairFields.right _ _) (.refl _) (.conjRight (.conjRight kids)))
  exact F.finish (paired (headEq _ _) _ _) (replaceHead (k := k) (.conjLeft kids) (combine (k := k) _ L B))

def atObject (F : Frame k Δ H r d i N p s log key t v (tagTerm 10 f) x c h m y (tagTerm 10 g))
    (old : Proof Δ (input k N p s log t v (tagTerm 10 f) x c h y (tagTerm 10 g))) :
    Proof Δ (Parametric.valid k.op N p s log v (tagTerm 10 f) x (output H d i r)) := by
  have kids := Parametric.object (Proof.conjRight old)
  have dir := eitherObject (Proof.conjLeft old) (Proof.conjLeft (Proof.conjRight kids))
  have B := F.child (.conjLeft (smallerChildren (k := k) (.conjRight old))) (fitOfGap (zeroAdd _))
    (toObject F.eq) dir (.conjRight (.conjRight kids))
  exact F.finish (obj (headEq _ _) _ _)
    (replaceHead (k := k) (.conjLeft kids) (packObject (k := k) _ _ (.conjLeft (.conjRight kids)) B))

def atNumber (F : Frame k Δ H r d i N p s log key t v (tagTerm 11 f) x c h m y (tagTerm 11 g))
    (old : Proof Δ (input k N p s log t v (tagTerm 11 f) x c h y (tagTerm 11 g))) :
    Proof Δ (Parametric.valid k.op N p s log v (tagTerm 11 f) x (output H d i r)) := by
  have kids := Parametric.number (Proof.conjRight old)
  have dir := eitherNumber (lhs x) (Proof.conjLeft old)
  have B := F.child (.conjLeft (smallerChildren (k := k) (.conjRight old))) (fitOfGap (zeroAdd _))
    (toNumber F.eq) dir (.conjRight kids)
  exact F.finish (num (headEq _ _) _ _) (replaceHead (k := k) (.conjLeft kids) (packNumber (k := k) _ _ B))

def atLeaf (F : Frame k Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k N p s log t v f x c h y g))
    (stop : Proof Δ (Cert.terminalTag f)) :
    Proof Δ (Parametric.valid k.op N p s log v f x (output H d i r)) :=
  F.finish (terminal stop _ _) (terminalTree old stop)

section
variable (F : Frame k Δ H r d i N p s log key t v f x c h m y g)
    (old : Proof Δ (input k N p s log t v f x c h y g))
include F old

def specialize (ef : Proof Δ (.eq f a)) (eg : Proof Δ (.eq g b))
    (step : Frame k Δ H r d i N p s log key t v a x c h m y b →
      Proof Δ (input k N p s log t v a x c h y b) →
      Proof Δ (Parametric.valid k.op N p s log v a x (output H d i r))) :
    Proof Δ (Parametric.valid k.op N p s log v f x (output H d i r)) :=
  Parametric.relabel (.refl _) ef.symmEq (.refl _) (step (F.recode ef eg)
    (.conjIntro (eitherRecode ef eg (.conjLeft old))
      (Parametric.relabel (.refl _) eg (.refl _) (.conjRight old))))

def dispatch : Proof Δ (Parametric.valid k.op N p s log v f x (output H d i r)) := by
  have tag := eitherTag (Proof.conjLeft old)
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

def prove (ih : Proof Δ (below (test k) H (context N p s log key r) (addr H d i)))
    (e : Proof Δ (.eq (request branch i r) (pack t v f x c h m y g))) :
    Proof Δ (query (test k) H (context N p s log key r) d i) := by
  let A := allowed H d i c
  let B := eitherAt s y v g f
  let C := Parametric.valid k.op N p s log y g x c
  have F : Frame k (C :: B :: A :: Δ) H r d i N p s log key t v f x c h m y g :=
    ⟨PRA.under C (PRA.under B (PRA.under A ih)),PRA.under C (PRA.under B (PRA.under A e)),
      .logical (.premise (.succ (.succ .zero)))⟩
  exact submit e (.impIntro (.impIntro (.impIntro (dispatch F
    (.conjIntro (.logical (.premise (.succ .zero))) (.logical (.premise .zero)))))))

def inductionStep (k : Guard) : Step (test k) := by
  intro n Γ H z d i ih
  have e := mapTwo .pairCode (Proof.refl (Δ := Γ) H) (Path.Copy.restore z)
  have previous := (mapTwo (Inputs.check (guarded (test k))) (.refl _) e.symmEq).eqTrans ih
  exact (mapTwo (test k) (.refl _) e).eqTrans (prove previous (Path.Copy.unpack _))

/-- The induction is on numerical path addresses in PRA. No external
well-formedness hypothesis on the proof code is needed. -/
def rebuildEither (dir : Proof Δ (eitherAt s y v g f))
    (old : Proof Δ (Parametric.valid k.op N p s log y g x c)) :
    Proof Δ (Parametric.valid k.op N p s log v f x (rebuild t v f x c h y g)) := by
  let r := pack t v f x c h .zero y g
  have law := extract (initial (Δ := Δ) (inductionStep k) c (context N p s log .zero r))
    (atRoot branch r)
  exact .impElim (.impElim (.impElim law (root c)) dir) old


def rebuildValid (dir : Proof Δ (matchAt s y v g f))
    (old : Proof Δ (Parametric.valid k.op N p s log y g x c)) :
    Proof Δ (Parametric.valid k.op N p s log v f x (rebuild t v f x c h y g)) :=
  rebuildEither (k := k) (viaBoard dir) old

def reframe (eq : Proof Δ (Context.equalEnv v y))
    (old : Proof Δ (Parametric.valid k.op N p s log y f x c)) :
    Proof Δ (Parametric.valid k.op N p s log v f x (rebuild t v f x c h y f)) :=
  rebuildEither (k := k) (viaEnv (.refl _) eq) old

end TagReturn
end Retain
end Path
end ProofTree

end TreeScan.Travel.Agreement
end TimeTravelZF.Aux.Replay.Numeric.Internal
