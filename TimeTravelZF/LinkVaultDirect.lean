import TimeTravelZF.LinkVaultCommon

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
variable {driver : Program 4} {op : Nat} {key frame deps : Term n}

def fieldsAt (op : Nat) (d ctx w xs : Term n) := input (tagTerm op d) ctx (pair w xs)

def supplies (q : Program 3) (op : Nat) (d ctx w xs f arg : Term n) :=
  Formula.eq (.app q (fieldsAt op d ctx w xs)) (pair (Exit.get ctx xs (neg f)) arg)

def graphDispatch (N p g s pc w xs ctx d : Term n) (lo : 10 ≤ op) (hi : op < 17) :
    let ys := Multi.pr N p g s (Multi.leaf op d ctx pc w xs)
    Proof Δ (.eq (.app Numeric.execute ys) (.app (leafCode graphArgs) ys)) := by
  let ys := Multi.pr N p g s (Multi.leaf op d ctx pc w xs)
  have h := Multi.route (Δ := Δ) N p g s .zero op d ctx .zero .zero pc w xs
  have code : Proof Δ (.eq (.app Multi.codeP ys) (.numeral (10 + (op-10)))) := by
    rw [show 10 + (op-10) = op by omega]; exact h.op
  exact takeSucc _ _ _ ys (Proof.impElim (zeroCases _) h.head)
    (skipLt 10 (op-10) _ code (underLimit 17 hi _ h.op (.refl _)))

def directEmit {q : Program 3}
    (dispatch : let ys := Multi.pr N (tableAt p) g s (Multi.leaf op b ctx pc w xs)
      Proof Δ (.eq (.app Numeric.execute ys) (.app (leafCode q) ys)))
    (req : Proof Δ (supplies q op b ctx w xs f arg))
    (sel : Proof Δ (selected ctx xs (neg f) (denial y t frame deps)))
    (ret : Return Δ N s y t j a d u v y) :
    Proof Δ (Multi.sends N p g s (Multi.leaf op b ctx pc w xs)
      (push (Travel.move y t y t j) .zero) (Exit.next (tableAt p) frame deps arg j)) := by
  let c := Multi.leaf op b ctx pc w xs
  let ys := Multi.pr N (tableAt p) g s c
  have z : Proof Δ (.eq (.app (.proj 2) ys) (Anchor.packed g s c)) := .equation (.proj 2 ys)
  have board := firstField (secondField z)
  have ctl := secondField (secondField z)
  have cell := (firstEq (firstField ctl)).eqTrans (headEq _ _)
  have fields := secondField ((firstEq cell).eqTrans (headEq _ _))
  have query := (ternaryComp q _ _ _ ys (firstField fields) (secondField fields) (secondField ctl)).eqTrans
    (req.eqTrans (mapTwo .pairCode (getEq sel) (.refl _)))
  have invoke := ternaryComp Numeric.invoke (.proj 1) _ _ ys (.equation (.proj 1 ys))
    ((unaryComp .pred _ ys board).eqTrans (predSucc _)) query
  exact (emitEq compiler Numeric.execute N p (Anchor.packed g s c)).eqTrans
    (dispatch.eqTrans (invoke.eqTrans (invokeEq _ ret _ _ _)))

def graphReady (old : Funding.Ready Δ driver p i g s (Funding.terminal op b ctx) pc w xs)
    (lo : 10 ≤ op) (hi : op < 17)
    (req : Proof Δ (supplies graphArgs op b ctx w xs f arg))
    (src : Proof Δ (Denials.chosen ((source driver).budget p) p s ctx xs
      y t j a d u v key f l frame deps)) :
    Funding.Ready Δ driver p (.unary .succ i) (push (Travel.move y t y t j) g)
      (result s a d u v j t) l (.unary .succ key) (Exit.branch key frame)
      (shifted arg j deps) := by
  have q := Proof.conjRight src
  have use := Proof.conjRight q
  have ret := Denials.useLive (Proof.conjRight use)
  have cmd := directEmit (p := p) (g := g) (pc := pc) (graphDispatch _ _ _ _ _ _ _ _ _ lo hi)
    req (Proof.conjLeft q) ret
  have play := Multi.empty (Proof.conjLeft (Proof.conjRight old.site.sync.state))
  exact (Denials.rowOf (.conjLeft use)).resume
    (Multi.sync old.site.sync cmd (play.trip ret.guards) (Multi.nonempty _ _))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
