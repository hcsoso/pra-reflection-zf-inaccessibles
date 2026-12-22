import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationShift
set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA
variable {n : Nat} {Δ : List (Formula n)}
namespace TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
open Script.Scan Inputs Inputs.Archive Inputs.Archive.Links
open Arithmetic.Certificate
open Arithmetic.Certificate.Parameter.ScanTable.LaunchCode.ForEngine.Outer
open Grid Birth Anchor ObjectWalk
variable {g x y t a b d i j k m r v w : Term n}
set_option maxRecDepth 6800
set_option maxHeartbeats 240000

namespace Reading
variable (op : Program 3)
open Library.Partial
open Inputs.Archive.Links.Cert.Vault.Dynamic

open Annotation (consEq)
open NumberLift (fixed)
variable {f h s u z : Term n}

def slots (r k u v : Term n) := ShiftLink.reads r (fst k) (snd k) (snd v) (snd u)

/-- Use the two Walk addresses and retain a common slot bound throughout. -/
def conditions (f r s g t k u v : Term n) :=
  Formula.conj (.eq (D op (snd k) f (plus (Rename.depth u s) (fst k))) g)
    (.conj (Internal.lower r f)
    (.conj (Internal.lower s f) (.conj (Internal.lower (fst u) s)
    (.conj (Internal.lower t g) (.conj (Internal.lower (fst v) t)
    (.conj (.eq (Rename.depth u s) (Rename.depth v t)) (.conj (slots r k u v) (fixed f))))))))
def claim (f r h s g t k u v : Term n) :=
  Formula.imp (.eq f h) (.imp ((conditions op) f r s g t k u v) (Project.same f s g t u v))
def schema : Formula 9 :=
  (claim op) (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8)
theorem free : QuantifierFree (schema op) := by
  repeat' first | apply QuantifierFree.conj | apply QuantifierFree.imp | exact .eq _ _
set_option maxHeartbeats 800000 in
theorem inst (f r h s g t k u v : Term n) :
    (schema op).subst (Project.vals f r h s g t k u v) = (claim op) f r h s g t k u v := by
  simp only [schema,Project.vals,claim,conditions,Project.same,Walk.entry,D,Ternary.run,Term.subst_ternary,ShiftLink.reads,Env.get,NumberLift.term,Elevate.num,Consistency.num,plus,slots,SlotMap.reads,SlotMap.args,
    Inputs.passes,Inputs.bad,fixed,Opening.R,Evaluation.raw,AddressCode.quoted,pair,
    Term.subst_zero,Rename.key,Rename.depth,
    fst,snd,Internal.lower,Formula.subst,Term.subst_binary,Term.subst_unary,Term.subst,Fin.cases_zero]
  rfl
def test : Program 2 := .comp (Test.code (schema op)) Project.fields
def below (k u v i : Term n) := Inputs.passes (test op) i (Project.env k u v)
def testEq (f r h s g t k u v : Term n) :
    Proof Δ (.eq (.binary (test op) (Project.index f r h s g t) (Project.env k u v))
      (.app (Test.code (schema op)) (Project.vals f r h s g t k u v))) := by
  let ys : Fin 2 → Term n := Fin.cases (Project.index f r h s g t) (Fin.cases (Project.env k u v) Fin.elim0)
  have D : Proof Δ (.eq (.app (.proj 0) ys) (Project.index f r h s g t)) := .equation (.proj 0 ys)
  have E : Proof Δ (.eq (.app (.proj 1) ys) (Project.env k u v)) := .equation (.proj 1 ys)
  have A := (unaryComp .leftCode _ ys D).eqTrans (pairFields.left _ _)
  have B := (unaryComp .rightCode _ ys D).eqTrans (pairFields.right _ _)
  have C := (unaryComp .leftCode _ ys B).eqTrans (pairFields.left _ _)
  have F := (unaryComp .rightCode _ ys B).eqTrans (pairFields.right _ _)
  have G := (unaryComp .rightCode _ ys E).eqTrans (pairFields.right _ _)
  refine Proof.replaceArgs (f := Test.code (schema op)) (xs := argumentTerms ys Project.fields)
    (ys := Project.vals f r h s g t k u v) (.equation (.comp _ Project.fields ys)) ?_
  exact consEq ((unaryComp .leftCode _ ys A).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys A).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys C).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys C).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys F).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys F).eqTrans (pairFields.right _ _))
    (consEq ((unaryComp .leftCode _ ys E).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .leftCode _ ys G).eqTrans (pairFields.left _ _))
    (consEq ((unaryComp .rightCode _ ys G).eqTrans (pairFields.right _ _))
    (fun i => Fin.elim0 i)))))))))
def earlier (ih : Proof Δ ((below op) k u v i))
    (lt : Proof Δ (Internal.lower i (.unary .succ (Project.index f r f s g t))))
    (ok : Proof Δ ((conditions op) f r s g t k u v)) : Proof Δ (Project.same f s g t u v) := by
  have e := (Test.correct _ (free op)).take
    (((testEq op) f r f s g t k u v).symmEq.eqTrans (Inputs.read ih lt))
  rw [inst] at e
  exact .impElim (.impElim e (.refl _)) ok


structure Frame (Δ : List (Formula n)) (f r s g t k u v : Term n) where
  ih : Proof Δ ((below op) k u v (Project.index f r f s g t))
  eq : Proof Δ (.eq (D op (snd k) f (plus (Rename.depth u s) (fst k))) g)
  fit : Proof Δ (Internal.lower r f)
  L : Rename.Room Δ f s u
  B : Rename.Room Δ g t v
  depth : Proof Δ (.eq (Rename.depth u s) (Rename.depth v t))
  param : Proof Δ (slots r k u v)
  reg : Proof Δ (fixed f)

def pack (eq : Proof Δ (.eq (D op (snd k) f (plus (Rename.depth u s) (fst k))) g)) (fit : Proof Δ (Internal.lower r f))
    (L : Rename.Room Δ f s u) (B : Rename.Room Δ g t v)
    (depth : Proof Δ (.eq (Rename.depth u s) (Rename.depth v t)))
    (param : Proof Δ (slots r k u v)) (reg : Proof Δ (fixed f)) : Proof Δ ((conditions op) f r s g t k u v) :=
  .conjIntro eq (.conjIntro fit (.conjIntro L.fits (.conjIntro L.cap
    (.conjIntro B.fits (.conjIntro B.cap (.conjIntro depth (.conjIntro param reg)))))))

def make (ih : Proof Δ ((below op) k u v (Project.index f r f s g t)))
    (ok : Proof Δ ((conditions op) f r s g t k u v)) : (Frame op) Δ f r s g t k u v := by
  have p := Proof.conjRight (Proof.conjRight ok)
  have q := Proof.conjRight (Proof.conjRight p)
  have m := Proof.conjRight (Proof.conjRight q)
  exact ⟨ih,.conjLeft ok,.conjLeft (.conjRight ok),⟨.conjLeft p,.conjLeft (.conjRight p)⟩,
    ⟨.conjLeft q,.conjLeft (.conjRight q)⟩,.conjLeft m,m.conjRight.conjLeft,m.conjRight.conjRight⟩

variable {op}
variable (H : (Frame op) Δ f r s g t k u v)
include H
def Frame.weaken (P : Formula n) : (Frame op) (P :: Δ) f r s g t k u v :=
  ⟨PRA.under P H.ih,PRA.under P H.eq,PRA.under P H.fit,⟨PRA.under P H.L.fits,PRA.under P H.L.cap⟩,
    ⟨PRA.under P H.B.fits,PRA.under P H.B.cap⟩,PRA.under P H.depth,PRA.under P H.param,PRA.under P H.reg⟩

def Frame.output (e : Proof Δ (.eq f a)) (d : Proof Δ (.eq (D op (snd k) a (plus (Rename.depth u s) (fst k))) b)) :
    Proof Δ (.eq g b) :=
  H.eq.symmEq.eqTrans ((Instantiation.move op (snd k) _ e).eqTrans d)

def Frame.move (e : Proof Δ (.eq f a)) (d : Proof Δ (.eq (D op (snd k) a (plus (Rename.depth u s) (fst k))) b))
    (go : (Frame op) Δ a r s b t k u v → Proof Δ (Project.same a s b t u v)) :
    Proof Δ (Project.same f s g t u v) := by
  have z := H.output e d
  have key := mapTwo .pairCode (mapTwo .pairCode e (.refl r))
    (mapTwo .pairCode (mapTwo .pairCode e (.refl s)) (mapTwo .pairCode z (.refl t)))
  have ih := (mapTwo (Inputs.check (test op)) key.symmEq (.refl _)).eqTrans H.ih
  have m := go ⟨ih,d,replaceBound (.refl _) e H.fit,H.L.change e,H.B.change z,H.depth,H.param,NumberLift.rewrite e.symmEq H.reg⟩
  exact (Walk.change true s u e).eqTrans (m.eqTrans (Walk.change true t v z.symmEq))

end Reading

end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
end TimeTravelZF.Aux.Replay.Numeric.Internal

