import TimeTravelZF.LinkCertFlat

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

def State.clashLeaf (old : State Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx))
    (form : Proof Δ (Formula.eq (hd f) (.numeral 9)).neg) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    State Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)) book log
      (push (pick ctx refs f) (children r))
      (push (node (Cert.header (sourceF r) (sent j (pick ctx xs f))
        (moved (keyData t) (Annotation.page t) (pick ctx a f)) (pick ctx refs f)) .zero .zero)
        (Env.get vault (number r))) vault :=
  (old.resume en).finishLeaf (sourceNotPair old en form)

def State.clashPair (old : State Δ driver p i g s (clashAddr f ctx) ctx pc w xs a book log refs kids vault)
    (en : Proof Δ (enabled clashRule Replace.scanner (clashAddr f ctx) ctx))
    (form : Proof Δ (flat f)) :
    let t := pick ctx a (neg f)
    let r := pick ctx refs (neg f)
    let y := keyDot t
    let z := markDot t
    let j := origin t
    State Δ driver p (.unary .succ i) (push (Travel.move y z y z j) g)
      (result s (keyData t) (markData t) (Annotation.page t) (Annotation.pivot t) j z)
      (Annotation.left t) (push (sourceF r) (context r)) (.unary .succ (counter t))
      (Exit.branch (counter t) (Annotation.frame t)) (shifted (pick ctx xs f) j (Annotation.deps t))
      (push (moved (keyData t) (Annotation.page t) (pick ctx a f)) (notes r)) book log
      (push (pick ctx refs f) (children r))
      (push (transferred (keyData t) (Annotation.page t) j (sourceF r)
        (pick ctx xs f) (pick ctx kids f)) (Env.get vault (number r))) vault := by
  have hits := both en
  have key := Annotation.choose old.live.state.run.state.checked.inputs (Proof.conjLeft hits)
  have link := Links.choose old.live.state.run.active (Proof.conjLeft hits)
  have arg := selectedCert old.live.certs (Proof.conjRight hits)
  exact (old.resume en).finish (flatCarry (Proof.conjRight (Proof.conjRight key)) arg
    (Proof.conjRight (Proof.conjRight link)) form)
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
