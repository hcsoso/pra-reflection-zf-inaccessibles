import TimeTravelZF.LinkVaultGuardLift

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
def insert {j : Nat} (ne : j ≠ 6) (other : j ≠ 8)
    (tag : Proof Δ (.eq (hd f) (.numeral j)))
    (old : Proof Δ (live w ctx a refs)) (t r : Term n) :
    Proof Δ (live w (push f ctx) (push t a) (push r refs)) :=
  .conjIntro (Library.Eval.addEntry (.conjLeft old)
    (.impIntro (.absurd (.impElim (Anchor.distinct j 6 ne)
      ((PRA.under _ tag.symmEq).eqTrans assumeEq)))))
    (Inputs.extend (.conjRight old) (give (.impIntro (.absurd (.impElim
      (Anchor.distinct j 8 other) ((PRA.under _ tag.symmEq).eqTrans assumeEq))))))

def received (old : Proof Δ (saved log)) (hit : Proof Δ (pointsTo log k (tagTerm 11 f) t r))
    (c : Term n) :
    Proof Δ (live (Exit.branch (counter t) (Annotation.frame t)) (push (sourceF r) (context r))
      (push (note c) (notes r)) (push (pointer c) (children r))) :=
  insert (j := 11) (by decide) (by decide)
    ((Proof.conjLeft (weak (Proof.conjRight (Proof.conjRight hit)))).symmEq.eqTrans (headEq _ _))
    (recover old hit) _ _

def returned (xs l : Term n) (q : Num)
    (old : Proof Δ (live w ctx a refs)) (archive : Proof Δ (saved log))
    (links : Proof Δ (availableNow log ctx a refs))
    (no : Proof Δ (mem ctx (neg (tagTerm 11 (val (form A))))))
    (src : Builds Δ (Library.Encode.env Γ) ctx) (pos : A.instN q ∈ Γ)
    (body : Proof Δ (.eq (tl (sourceF (pick ctx refs (neg (tagTerm 11 (val (form A))))))) (val (form B))))
    (dst : Builds Δ (Library.Encode.env H) (context (pick ctx refs (neg (tagTerm 11 (val (form A))))))) :
    let key := neg (tagTerm 11 (val (form A)))
    let t := pick ctx a key
    let r := pick ctx refs key
    let v := Exit.branch (counter t) (Annotation.frame t)
    let y := reopened w (val (num q)) ctx xs l (origin t) (context r) (Annotation.deps t) r
    let fr := Env.extended true v (lhs y)
    let tail := val (Library.Encode.env (H.map F.liftN))
    Proof Δ (.conj (Library.Eval.sound fr (push (tl (sourceF r)) tail))
      (.conj (aligned test fr tail (notes r) (children r))
        (agreement w fr (val (form (A.instN q))) (tl (sourceF r))))) := by
  let key := neg (tagTerm 11 (val (n := n) (form A)))
  let t := pick ctx a key
  let r := pick ctx refs key
  let y := reopened w (val (num q)) ctx xs l (origin t) (context r) (Annotation.deps t) r
  have e := access old archive links no
  have prev := Proof.conjLeft (Proof.conjRight e)
  have out := Correspondence.onReturn xs l (origin t) (Annotation.deps t) q
    (Proof.conjLeft e) body (Proof.conjLeft old) src pos (Proof.conjRight (Proof.conjRight e))
    (Proof.conjLeft prev) dst
  exact .conjIntro (.conjLeft out) (.conjIntro (.conjRight (numbers prev dst (lhs y)))
    (.conjRight (.conjRight out)))
end Frozen
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
