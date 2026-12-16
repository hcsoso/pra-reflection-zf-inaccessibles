import TimeTravelZF.LinkVaultGuardState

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
open Source.Quote Library.Encode
variable {Γ H : Ctx} {A B : F}
def peel (A : F) (eq : Proof Δ (.eq f (val (form A))))
    (tag : Proof Δ (.eq (hd f) (.numeral 8))) :
    Proof Δ (.eq (numeric w f) (tagTerm 8 (numeric w (tl f)))) := by
  have e := (mapOne .leftCode (mapOne .pred eq)).symmEq.eqTrans tag
  cases A
  case neg B =>
    have raw := eq.eqTrans (Library.Encode.tag 8 (Library.Encode.ident (form B)))
    have body := (mapOne .rightCode (mapOne .pred raw)).eqTrans (tailEq _ _)
    have inner := (codeEq (w := w) (v := w) (.refl _) body).eqTrans (Library.Partial.Walk.codeEq w B)
    exact (codeEq (.refl _) eq).eqTrans ((Library.Partial.Walk.codeEq w (.neg B)).eqTrans
      (mapTwo .nodeCode (.refl _) inner.symmEq))
  all_goals simp only [form] at e; exact other e (by decide)

def peelLink (src : Proof Δ (.eq f (val (form A)))) (dst : Proof Δ (.eq h (val (form B))))
    (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h)) :
    Proof Δ (.imp (.eq (hd h) (.numeral 8)) (agreement v w (tl h) (tl f))) := by
  let P := Formula.eq (hd h) (.numeral 8)
  have tag := (PRA.under P (Proof.conjLeft (weak same))).eqTrans assumeEq
  have left := peel (w := w) A (PRA.under P src) tag
  have right := peel (w := v) B (PRA.under P dst) assumeEq
  exact .impIntro (Library.Partial.Walk.strip 8 (right.symmEq.eqTrans
    ((PRA.under P link.symmEq).eqTrans left)))

def transfer (src : Proof Δ (.eq f (val (form A)))) (dst : Proof Δ (.eq h (val (form B))))
    (ok : Proof Δ (Library.Eval.holds w f)) (link : Proof Δ (agreement w v f h)) :
    Proof Δ (Library.Eval.holds v h) := by
  have one := Library.Eval.addEntry (Library.Eval.empty w) (NumericRows.transfer src.symmEq ok)
  have facts := Library.Eval.hypotheses (Γ := [A]) one
    (cons (Library.Encode.ident _) Library.Encode.zero)
  have eq := (codeEq (w := w) (v := w) (.refl _) src.symmEq).eqTrans
    (link.eqTrans (codeEq (w := v) (v := v) (.refl _) dst))
  have out := Library.Partial.Walk.transport (A := A) (B := B) facts (List.mem_cons_self ..) eq
  exact NumericRows.transfer dst (NumericRows.entry _ out (List.mem_cons_self ..))

def resume (b u : Term n) (old : Proof Δ (live w ctx a refs))
    (prev : Proof Δ (live v g ann kids)) (pos : Proof Δ (mem ctx f))
    (src : Proof Δ (.eq f (val (form A)))) (dst : Proof Δ (.eq h (val (form B))))
    (same : Proof Δ (compatible f h)) (link : Proof Δ (agreement w v f h)) :
    Proof Δ (live v (push h g) (push (moved b u (pick ctx a f)) ann)
      (push (pick ctx refs f) kids)) :=
  .conjIntro (Library.Eval.addEntry (.conjLeft prev)
    (transfer src dst (Library.Eval.atMember (.conjLeft old) pos) link))
    (Inputs.extend (.conjRight prev) (carry b u same
      (.conjRight (.conjRight (Inputs.select (.conjRight old) pos))) (peelLink src dst same link)))
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
