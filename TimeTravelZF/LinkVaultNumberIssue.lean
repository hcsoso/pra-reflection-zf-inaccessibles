import TimeTravelZF.LinkVaultNumberCall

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
variable {driver : Program 4}
def numberReceiver (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r)) :
    Proof Δ (.eq (sourceF r) (tagTerm 11 (tl (sourceF r)))) :=
  Transport.numberTag ((Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))).symmEq.eqTrans (headEq _ _))

def numberOutput (w b ctx xs l j : Term n) :
    Proof Δ (.eq (sent j (numArg w b ctx xs l))
      (tagTerm 4 (pair (.binary numberAt w b) (sent j (Exit.get ctx xs (Exit.premise l)))))) :=
  Transport.sendNum _ _ _

def sendNumber (same : Proof Δ (compatible h f)) (call : Proof Δ (Denials.usable N p s (keyDot t) (markDot t) (origin t)
      (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) (counter t)
      (tagTerm 11 f) (Annotation.left t)))
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 f) t r))
    (old : Proof Δ (Cert.valid (world N p s) (scope log) h x c)) :
    Proof Δ (Cert.valid (world N p (returnsTo s t)) (scope log) (tl (sourceF r))
      (sent (origin t) x) (bodyTree t r c)) := by
  have grade := (Proof.conjRight same).eqTrans
    (Denials.binderRank 1 f).symmEq
  have matchBody := Signature.unbindNumber
    (Links.join (Proof.conjRight (Proof.conjRight hit)) (formulaEq (numberReceiver hit)))
  exact Transport.carry call old (Links.join same matchBody)
    (replaceBound (.refl _) grade.symmEq (withinSelf _))

def State.quoteNumberInstance (old : State Δ driver p i g s (unaryCell 9 (pair f b) ctx l) ctx pc w xs a book log refs kids vault)
    (negative : Proof Δ (mem ctx (neg (tagTerm 11 f))))
    (pos : Proof Δ (mem ctx (Exit.premise l)))
    (same : Proof Δ (compatible (Exit.premise l) f)) :
    let t := pick ctx a (neg (tagTerm 11 f))
    let r := pick ctx refs (neg (tagTerm 11 f))
    let y := sent (origin t) (numArg w b ctx xs l)
    let c := envelope (sourceF r) y (bodyTree t r (pick ctx kids (Exit.premise l)))
    Proof Δ (Cert.valid (world ((source driver).budget p) p (returnsTo s t)) (scope log)
      (tl (sourceF r)) (rhs y) (lhs c)) ×
    Proof Δ (.eq y (tagTerm 4 (pair (.binary numberAt w b)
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
  have carried := sendNumber same (Proof.conjRight (Proof.conjRight key)) link (Cert.lookup old.live.certs pos)
  have out := numberOutput (Δ := Δ) w b ctx xs l (origin (pick ctx a (neg (tagTerm 11 f))))
  have body := (mapOne .rightCode ((mapOne .rightCode (mapOne .pred out)).eqTrans (tailEq _ _))).eqTrans
    (pairFields.right _ _)
  exact ⟨Transport.replaceTree ((mapOne .leftCode (tailEq _ _)).eqTrans (pairFields.left _ _))
      (relabel (.refl _) body.symmEq carried), out, old.receive link
    (readyNum run.state.checked.state key) (sealNumber tag out carried)⟩

open Library Library.Encode Source.Quote
variable {R : Formula n} {idx o m : Nat} {path : List Bool} {Γ : Ctx}
variable (old : State Δ driver p i g s x ctx pc w xs a book log refs kids vault)
  (step : Next Δ driver p i R)
include old step

def atNumberInstance (A : F) (b : Num) (u : Tree)
    (h : Reach (startAt idx) path ⟨.instanceN A b u,o,m,Γ⟩)
    (ok : Library.Site.Valid ⟨.instanceN A b u,o,m,Γ⟩) :
    Proof Δ (.imp (.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)) R) := by
  simp only [Library.Site.Valid,Normal,Tree.check,Bool.and_eq_true,containsAt_iff] at ok
  obtain ⟨⟨pos,rfl⟩,⟨⟨_,negative⟩,_⟩⟩ := ok
  let test := Formula.conj (.eq x (Library.address (idx,path))) (.eq (TreeScan.ctx x) ctx)
  have e := branchAssumption (Δ := Δ) test
  have eq := (Proof.conjLeft e).eqTrans (exactAddress h)
  have same := ((ctxMap eq).eqTrans (Stock.addressContext _ _ _ _)).symmEq.eqTrans (.conjRight e)
  have ea := Encode.ident (Δ := test :: Δ) (form A)
  have eb := Encode.ident (Δ := test :: Δ) (form (A.instN b))
  have key := Encode.join ea (Encode.ident (num b))
  have child := tip eb (cons (Encode.tag 8 eb) same)
  have shape := Encode.one 9 key same child
  have active := (old.extend test).rewrite (eq.eqTrans shape)
  have no := memberBridge (presentAt same negative (Encode.tag 8 (Encode.tag 11 ea)))
  let y := val (n := n) (form (A.instN b))
  have prem : Proof (test :: Δ) (.eq (Exit.premise (clashCell y (deniedCtx y ctx))) y) :=
    Inst.suppliedEq (cellContext _ _ _ _ _)
  have hit := memberBridge (presentAt same pos prem.symmEq)
  have sig := Signature.reverse (Signature.numbers (Δ := test :: Δ) A (ZF.push b Signed.Term.var))
  exact .impIntro (step (active.quoteNumberInstance no hit (Links.join (formulaEq prem) sig)).2.2)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
