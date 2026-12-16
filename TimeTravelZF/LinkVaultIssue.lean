import TimeTravelZF.LinkVaultInstance

set_option autoImplicit false
namespace TimeTravelZF.Aux.Replay.Numeric.Internal
open Arithmetic Arithmetic.Program PRLogic PRA

variable {n : Nat} {Δ : List (Formula n)}


namespace TreeScan.Travel.Inputs.Archive.Links
open Script.Scan Anchor Lowering Exit Reindex Placement Funding Annotation
variable {s N g h x y t a b c d i j r u v z k m p l w pc xs arg ctx f batch out past book log refs ann orig kids : Term n}

namespace Cert
namespace Vault
variable {vault ident : Term n}
variable {driver : Program 4} {R : Formula n}

/-- The parent must supply the actual instance before the trip. -/
def instanceInput (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (eq : Proof Δ (.eq (Exit.premise l) (Inst.result f b))) :
    Proof Δ (Cert.valid (world ((source driver).budget p) p s) (scope log)
      (Inst.result f b) (Exit.get ctx xs (Exit.premise l)) (pick ctx kids (Exit.premise l))) :=
  relabel eq (.refl _) (lookup old.live.certs pos)

def instanceOutput (w b ctx xs l j : Term n) :
    Proof Δ (.eq (sent j (instArg w b ctx xs l))
      (tagTerm 3 (pair (plus (.unary .succ j) (.binary objectAt w b))
        (sent j (Exit.get ctx xs (Exit.premise l)))))) :=
  Multi.sendObj _ _ _

def envelope (f x c : Term n) := node (Cert.header f x .zero .zero) c .zero

def sealInstance (tag : Proof Δ (.eq (hd f) (.numeral 10)))
    (form : Proof Δ (.eq x (tagTerm 3 (pair a b))))
    (child : Proof Δ (Cert.valid s (scope log) (tl f) b c)) :
    Proof Δ (Cert.valid s (scope log) f x (envelope f x c)) := by
  have miss : Proof Δ (Formula.eq (hd f) (.numeral 8)).neg :=
    .impIntro (.impElim (Anchor.distinct 10 8 (by decide))
      ((PRA.under _ tag.symmEq).eqTrans assumeEq))
  have no : Proof Δ (Formula.eq f (neg (tl f))).neg := by
    refine .impIntro (.impElim (PRA.under _ miss) ?_)
    exact (mapOne .leftCode (mapOne .pred assumeEq)).eqTrans (headEq _ _)
  have link : Proof Δ (row Links.test (scope log) f .zero .zero) :=
    Links.encode (.impIntro (.absurd (.impElim (PRA.under _ miss) assumeEq)))
  have data := (mapOne .rightCode (mapOne .pred form)).eqTrans (tailEq _ _)
  have actual := ((mapOne .rightCode data).eqTrans (pairFields.right _ _)).symmEq
  have rebuilt := form.eqTrans (mapTwo .nodeCode (.refl _)
    ((PairRange.allPairs (tl x)).eqTrans data).symmEq)
  exact make (.conjIntro (Archive.other s x .zero no) (.conjIntro link
    (.conjIntro (.impIntro (.absurd (.impElim (Anchor.distinct 10 9 (by decide))
      ((PRA.under _ tag.symmEq).eqTrans assumeEq))))
      (.conjIntro (.impIntro (PRA.under _ (.conjIntro rebuilt (relabel (.refl _) actual child))))
        (.impIntro (.absurd (.impElim (Anchor.distinct 10 11 (by decide))
          ((PRA.under _ tag.symmEq).eqTrans assumeEq))))))))

def State.issue (old : State Δ driver p i g s (unaryCell 7 (pair f b) ctx l) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg (tagTerm 10 f))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (eq : Proof Δ (.eq (Exit.premise l) (Inst.result f b))) :
    let t := pick ctx a (neg (tagTerm 10 f))
    let r := pick ctx refs (neg (tagTerm 10 f))
    let y := sent (origin t) (instArg w b ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    Proof Δ (Cert.valid (world ((source driver).budget p) p (returnsTo s t)) (scope log)
      (tl (sourceF r)) (rhs y) (lhs c)) ×
    Proof Δ (.eq y (tagTerm 3 (pair (plus (.unary .succ (origin t)) (.binary objectAt w b))
      (sent (origin t) (Exit.get ctx xs (Exit.premise l)))))) ×
    State Δ driver p (.unary .succ i) (tripMoves g t) (returnsTo s t)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (push y (Annotation.deps t))
      (push (note c) (notes r)) book log (push (pointer c) (children r))
      (push c (Env.get vault (number r))) vault := by
  have run := old.live.state.run
  have key := Annotation.choose run.state.checked.inputs negative
  have link := Links.choose run.active negative
  have tag := (Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight link)))).symmEq.eqTrans (headEq _ _)
  have carried := sendBody (Proof.conjRight (Proof.conjRight key)) link (instanceInput old pos eq)
  have out := instanceOutput (Δ := Δ) w b ctx xs l (origin (pick ctx a (neg (tagTerm 10 f))))
  have body := (mapOne .rightCode ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _))).eqTrans
    (pairFields.right _ _)
  exact ⟨Transport.replaceTree ((mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _))
      (relabel (.refl _) body.symmEq carried), out, old.receive link
    (readyInstance run.state.checked.state key) (sealInstance tag out carried)⟩

def applyInstance (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
    (step : Next Δ driver p i R) :
    Proof Δ (.imp (enabled Inst.rule Replace.scanner x ctx) R) := by
  let F := enabled Inst.rule Replace.scanner x ctx
  have info := instFacts (branchAssumption (Δ := Δ) F)
  have st := (old.extend F).rewrite (Proof.conjLeft info)
  have data := Proof.conjRight info
  have rest := Proof.conjRight data
  exact .impIntro (step (st.issue (.conjLeft data) (.conjLeft rest) (.conjRight rest)).2.2)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
