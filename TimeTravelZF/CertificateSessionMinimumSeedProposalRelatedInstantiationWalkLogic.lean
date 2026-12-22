import TimeTravelZF.CertificateSessionMinimumSeedProposalRelatedInstantiationWalk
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
open Inaccessible.Induction Aux.Replay
open Annotation (consEq)
open NumberLift (fixed)
variable {f h s u z : Term n}



variable {op}
variable (H : (Frame op) Δ f r s g t k u v)
include H
def Frame.child (reg : Proof Δ (fixed a)) (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (q : Proof Δ (Internal.lower g (.unary .succ (D op (snd k) a (plus (Rename.depth u s) (fst k)))))) :
    Proof Δ (Project.same a s (D op (snd k) a (plus (Rename.depth u s) (fst k))) t u v) :=
  (earlier op) H.ih (Compare.smaller (sameLevel H.fit l)
    (Compare.smaller (sameLevel H.L.fits l) (sameLevel H.B.fits q)))
    ((pack op) (.refl _) (extendBound H.fit (extendBound l (withinNext (withinSelf _))))
      (H.L.below l) (H.B.below q) H.depth H.param reg)

def Frame.num (reg : Proof Δ (fixed a)) (l : Proof Δ (Internal.lower f (.unary .succ a)))
    (q : Proof Δ (Internal.lower g (.unary .succ (D op (snd k) a (.unary .succ (plus (Rename.depth u s) (fst k))))))) :
    Proof Δ (Project.same a (.unary .pred s) (D op (snd k) a (.unary .succ (plus (Rename.depth u s) (fst k)))) (.unary .pred t) u v) :=
  (earlier op) H.ih (Compare.smaller (sameLevel H.fit l)
    (Compare.smaller (TreeScan.underBinder H.L.fits l) (TreeScan.underBinder H.B.fits q)))
    ((pack op) (mapThree _ (.refl _) ((mapTwo .add (H.L.deeper l) (.refl _)).eqTrans (succAdd _ _)) (.refl (snd k))) (extendBound H.fit (extendBound l (withinNext (withinSelf _))))
      (H.L.bind l) (H.B.bind q) ((H.L.deeper l).eqTrans
        ((mapOne .succ H.depth).eqTrans (H.B.deeper q).symmEq)) H.param reg)

def Frame.small (lo : Proof Δ (Internal.lower (.numeral 4) (hd f))) :
    Proof Δ (Project.same f s g t u v) := by
  have tag := (Links.weak (compatibleAt (Δ := Δ) op (snd k) f (plus (Rename.depth u s) (fst k)))).conjLeft.eqTrans
    (mapOne .leftCode (mapOne .pred H.eq))
  exact (Project.low s u lo).eqTrans ((mapTwo .nodeCode tag (.refl _)).eqTrans
    (Project.low t v (replaceBound (.refl _) tag lo)).symmEq)

def Frame.both (tag : Proof Δ (.eq (hd f) (.numeral 9))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.pairEq (j := 8) tag) (lift9 op (snd k) _ _ _) fun J => ?_
  have reg := NumberLift.parts ((Opening.both _ _).symmEq.eqTrans J.reg)
  exact (Walk.at9 true _ _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _) (mapTwo .pairCode
    (J.child reg.conjLeft (leftSmaller _ _ _) (leftSmaller _ _ _))
    (J.child reg.conjRight (rightSmaller _ _ _) (rightSmaller _ _ _)))).eqTrans
    (Walk.at9 true _ _ _ _ J.B).symmEq)

def Frame.negative (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.unpack (j := 7) tag) (lift8 op (snd k) _ _) fun J => ?_
  have reg := NumberLift.body ((Opening.unary 8 (Consistency.form8 _)).symmEq.eqTrans J.reg)
  exact (Walk.at8 true _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.child reg (bodySmaller _ _) (bodySmaller _ _))).eqTrans (Walk.at8 true _ _ _ J.B).symmEq)

def Frame.object (tag : Proof Δ (.eq (hd f) (.numeral 10))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.unpack (j := 9) tag) (lift10 op (snd k) _ _) fun J => ?_
  have reg := NumberLift.body ((Opening.unary 10 (Consistency.form10 _)).symmEq.eqTrans J.reg)
  exact (Walk.at10 true _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.child reg (bodySmaller _ _) (bodySmaller _ _))).eqTrans (Walk.at10 true _ _ _ J.B).symmEq)

def Frame.binder (tag : Proof Δ (.eq (hd f) (.numeral 11))) :
    Proof Δ (Project.same f s g t u v) := by
  refine H.move (NumberFormula.unpack (j := 10) tag) (lift11 op (snd k) _ _) fun J => ?_
  have reg := NumberLift.body ((Opening.unary 11 (Consistency.form11 _)).symmEq.eqTrans J.reg)
  exact (Walk.at11 true _ _ _ J.L).eqTrans ((mapTwo .nodeCode (.refl _)
    (J.num reg (bodySmaller _ _) (bodySmaller _ _))).eqTrans (Walk.at11 true _ _ _ J.B).symmEq)

def Frame.number (hi : Proof Δ (Internal.lower (hd f) (.numeral 11))) :
    Proof Δ (Project.same f s g t u v) := by
  have miss : Elevate.Miss Δ (hd f) 11 := by
    intro j lt
    let P := Formula.eq (hd f) (.numeral j)
    have e : Proof (P :: Δ) P := assumeEq
    have l := replaceBound (.refl _) e.symmEq (Raise.numeralLe j 11 (Nat.le_of_lt lt))
    exact .impIntro (.impElim (Anchor.distinct j 11 (by omega))
      (e.symmEq.eqTrans (PairRange.antisymm (PRA.under P hi) l)))
  have q := Signature.expose (extendBound hi (Raise.numeralLe 10 11 (by decide)))
  have ok := NumberLift.rewrite q.symmEq H.reg
  exact H.binder (NumberLift.head (ok.symmEq.eqTrans (Elevate.unknownRead miss _)))

end Reading

end TreeScan.Travel.Agreement.ProofTree.Path.Retain.Related.Instantiation
end TimeTravelZF.Aux.Replay.Numeric.Internal

