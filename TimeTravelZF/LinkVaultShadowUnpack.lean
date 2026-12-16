import TimeTravelZF.LinkVaultShadowRows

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
namespace Frozen
open Correspondence
local notation "numeric" => Library.Partial.Walk.code
namespace Shadow
variable {q e : Term n}
open Source.Quote Library.Encode
variable {A B : F} {Γ : Ctx}
variable {zs : Term n} {driver : Program 4}
structure Checked (Δ : List (Formula n)) (driver : Program 4)
    (p i g s x ctx pc w xs a book log refs kids vault zs : Term n) where
  guarded : Guarded Δ driver p i g s x ctx pc w xs a book log refs kids vault
  labels : Proof Δ (covers w ctx kids zs)

def start (driver : Program 4) (p : Term n) (ok : Proof Δ (.eq (.unary refuteZF p) .one)) :
    let N := (source driver).budget p
    Checked Δ driver p .zero .zero (Anchor.initial N) (Reindex.root p) .zero
      .zero Reindex.emptyFrame .zero .zero .zero .zero .zero .zero .zero .zero :=
  ⟨Frozen.start driver p ok,Inputs.initial _ _⟩

def Checked.quotedUnpack (old : Checked Δ driver p i g s (unaryCell 3 d ctx l) ctx pc w xs a book log refs kids vault zs)
    (left : Proof Δ (.eq (fst d) (val (form A)))) (right : Proof Δ (.eq (snd d) (val (form B))))
    (hit : Proof Δ (mem ctx (tagTerm 9 d)))
    (child : Proof Δ (provesAt Library.rule l (push (fst d) (push (snd d) ctx)))) :
    let c := pick ctx kids (tagTerm 9 d)
    Checked Δ driver p (.unary .succ i) (moveList g s) (board ((source driver).budget p) g s)
      l (push (fst d) (push (snd d) ctx)) pc w (projected ctx xs d)
      (annotations c a) book log (pointers c refs) (trees c kids) vault (trees (pick ctx zs (tagTerm 9 d)) zs) := by
  have cert := Cert.lookup old.guarded.state.live.certs hit
  have parts := Proof.conjRight (Cert.split cert)
  have both := split left right (Proof.conjLeft cert) (lookup old.labels hit)
  have tail := insert old.guarded.ok right (Proof.conjLeft (Proof.conjRight parts)) (Proof.conjRight both)
  have full := insert tail left (Proof.conjLeft (Proof.conjLeft parts)) (Proof.conjLeft both)
  exact ⟨⟨old.guarded.state.quotedUnpack hit child,full,old.guarded.archive⟩,
    add (add old.labels (.conjRight both)) (.conjLeft both)⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
