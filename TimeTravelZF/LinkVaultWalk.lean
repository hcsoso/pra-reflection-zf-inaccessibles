import TimeTravelZF.LinkVaultLabel
import TimeTravelZF.BookWalkTruth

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
open Library.Eval Library.Encode Source.Quote
variable {Γ H : Ctx} {A B : F}
local notation "projected" => Library.Partial.Walk.code

def returnLink (xs l j h u : Term n) (q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form A))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form B))))
    (link : Proof Δ (.eq (projected w (tagTerm 11 (val (form A)))) (projected v (sourceF r)))) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    Proof Δ (.eq (projected w (val (form (A.instN q))))
      (projected (Env.extended true v (lhs y)) (val (form B)))) := by
  have src := Library.Encode.tag 11 (Library.Encode.ident (Δ := Δ) (form A))
  have dst := (numberReceiver hit).eqTrans ((mapTwo .nodeCode (.refl _) body).eqTrans
    (Library.Encode.tag 11 (Library.Encode.ident (form B))).symmEq)
  have key := Proof.conjLeft (reopenNumber w (val (num q)) ctx xs l j h u hit)
  exact Library.Partial.Walk.returnBody q key
    ((mapTwo (Library.Partial.Walk.run true) src (.refl _)).eqTrans
      (link.eqTrans (mapTwo (Library.Partial.Walk.run true) dst (.refl _))))

def returnSound (xs l j u : Term n) (q : Num)
    (hit : Proof Δ (pointsTo log (size log) (tagTerm 11 (val (form A))) t r))
    (body : Proof Δ (.eq (tl (sourceF r)) (val (form B))))
    (sender : Proof Δ (Library.Eval.sound w ctx)) (src : Builds Δ (Library.Encode.env Γ) ctx)
    (pos : A.instN q ∈ Γ)
    (link : Proof Δ (.eq (projected w (tagTerm 11 (val (form A)))) (projected v (sourceF r))))
    (receiver : Proof Δ (Library.Eval.sound v h)) (dst : Builds Δ (Library.Encode.env H) h) :
    let y := reopened w (val (num q)) ctx xs l j h u r
    let fr := Env.extended true v (lhs y)
    Proof Δ (Library.Eval.sound fr
      (push (tl (sourceF r)) (val (Library.Encode.env (H.map F.liftN))))) := by
  let y := reopened w (val (num q)) ctx xs l j h u r
  have facts := Library.Partial.Walk.transport (hypotheses sender src) pos
    (returnLink (ctx := ctx) xs l j h u q hit body link)
  exact addEntry (NumericRows.numberTail receiver dst (lhs y))
    (NumericRows.transfer body (NumericRows.entry _ facts (List.mem_cons_self ..)))
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
