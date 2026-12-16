import TimeTravelZF.LinkVaultShadowWitness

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

def deny (f q x t r : Term n) (link : Proof Δ (.eq q (numeric (Annotation.frame t) (sourceF r)))) :
    Proof Δ (valid (tagTerm 8 q) (node (Cert.header (neg f) x t r) .zero .zero)
      (node (tagTerm 8 q) .zero .zero)) := by
  have no (i : Nat) (h : 8 ≠ i) {R : Formula n} :
      Proof Δ (.imp (.eq (hd (tagTerm 8 q)) (.numeral i)) R) :=
    .impIntro (.absurd (.impElim (Anchor.distinct 8 i h)
      ((headEq _ _).symmEq.eqTrans assumeEq)))
  exact make (.conjIntro ((headEq _ _).eqTrans (headEq _ _).symmEq)
    (.conjIntro (.conjIntro (no 6 (by decide)) (no 7 (by decide)))
      (.conjIntro (.impIntro (PRA.under _ ((tailEq _ _).eqTrans link)))
        (.conjIntro (no 9 (by decide)) (.conjIntro (no 10 (by decide)) (no 11 (by decide)))))))

def cutLabel (w f : Term n) := node (tagTerm 8 (numeric w f)) .zero .zero

def cut (N s g ctx pc w xs l a refs log : Term n) (quoted : Proof Δ (.eq f (val (form A)))) :
    Proof Δ (valid (numeric w (neg f)) (cutTree N s g f ctx pc w xs l a refs log) (cutLabel w f)) := by
  have src : Proof Δ (.eq (neg f) (val (form (.neg A)))) :=
    (mapTwo .nodeCode (.refl _) quoted).eqTrans
      (Library.Encode.tag 8 (Library.Encode.ident _)).symmEq
  have label := (labelEq w src).eqTrans (mapTwo .nodeCode (.refl (.numeral 8)) (labelEq w quoted).symmEq)
  have fresh := Frozen.take (Frozen.issue (Δ := Δ) N s g f ctx pc w xs l a refs log)
  have link := (Frozen.codeEq (w := w) (v := w) (.refl _) (tailEq (.numeral 8) f).symmEq).eqTrans
    (Proof.impElim fresh (headEq _ _))
  exact change label.symmEq (deny _ _ _ _ _ link)

def Checked.quotedCut (old : Checked Δ driver p i g s (cutCell f ctx l r) ctx pc w xs a book log refs kids vault zs)
    (quoted : Proof Δ (.eq f (val (form A))))
    (left : Proof Δ (provesAt Library.rule l (push f ctx)))
    (right : Proof Δ (provesAt Library.rule r (deniedCtx f ctx))) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (Exit.moves s g) (Exit.dst N s g) r (push (neg f) ctx)
      (.binary skipLeft pc l) w (Exit.saved N s g (Exit.branch pc w) xs)
      (push (token N s g pc w xs l) a) (Ledger.insert N s g ctx xs a book)
      (Links.add N s g f ctx pc w xs l a refs log) (push (ref (size log) f ctx a refs) refs)
      (push (cutTree N s g f ctx pc w xs l a refs log) kids) (snoc vault kids) (push (cutLabel w f) zs) :=
  ⟨old.guarded.quotedCut left right,add old.labels (cut _ _ _ _ _ _ _ _ _ _ _ quoted)⟩

def Checked.restrict (old : Checked Δ driver p i g s (unaryCell 1 h ctx l) ctx pc w xs a book log refs kids vault zs)
    (sub : Proof Δ (Travel.sub h ctx)) (child : Proof Δ (provesAt Library.rule l h)) :
    let N := (source driver).budget p
    Checked Δ driver p (.unary .succ i) (moveList g s) (board N g s) l h pc w
      (Reindex.subset ctx h xs) (Reindex.subset ctx h a) book log (Reindex.subset ctx h refs)
      (Reindex.subset ctx h kids) vault (Reindex.subset ctx h zs) :=
  ⟨old.guarded.restrict sub child,Inputs.keep old.labels sub⟩
end Shadow
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
