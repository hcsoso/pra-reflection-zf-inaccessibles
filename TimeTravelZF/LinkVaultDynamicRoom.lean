import TimeTravelZF.LinkVaultDynamic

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
namespace Dynamic
open Library.Partial.Walk
variable {src : Bool} {R : Formula n}
structure Ready (Δ : List (Formula n)) (src : Bool) (f r t u v : Term n) where
  ih : Proof Δ (below src u v (key f r t))
  L : Rename.Room Δ f r u
  B : Rename.Room Δ f t v
  depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v t))
  param : Proof Δ (.eq (snd u) (snd v))

def pack (L : Rename.Room Δ f r u) (B : Rename.Room Δ f t v)
    (depth : Proof Δ (.eq (Rename.depth u r) (Rename.depth v t)))
    (param : Proof Δ (.eq (snd u) (snd v))) : Proof Δ (guard f r t u v) :=
  .conjIntro L.fits (.conjIntro L.cap (.conjIntro B.fits (.conjIntro B.cap (.conjIntro depth param))))

def ready (ih : Proof Δ (below src u v (key f r t))) (ok : Proof Δ (guard f r t u v)) :
    Ready Δ src f r t u v := by
  have q := Proof.conjRight (Proof.conjRight ok)
  have m := Proof.conjRight (Proof.conjRight q)
  exact ⟨ih,⟨.conjLeft ok,.conjLeft (.conjRight ok)⟩,⟨.conjLeft q,.conjLeft (.conjRight q)⟩,
    .conjLeft m,.conjRight m⟩

variable (h : Ready Δ src f r t u v)
include h
def Ready.weaken (P : Formula n) : Ready (P :: Δ) src f r t u v :=
  ⟨PRA.under P h.ih,⟨PRA.under P h.L.fits,PRA.under P h.L.cap⟩,
    ⟨PRA.under P h.B.fits,PRA.under P h.B.cap⟩,PRA.under P h.depth,PRA.under P h.param⟩

def Ready.recode (e : Proof Δ (.eq f a)) : Ready Δ src a r t u v :=
  ⟨(mapTwo (Inputs.check (test src)) (mapTwo .pairCode (mapTwo .pairCode e.symmEq (.refl _))
    (mapTwo .pairCode e.symmEq (.refl _))) (.refl _)).eqTrans h.ih,
    h.L.change e,h.B.change e,h.depth,h.param⟩

def Ready.child (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (agreesAt src a r t u v) :=
  earlier h.ih (Compare.smaller (sameLevel h.L.fits lt) (sameLevel h.B.fits lt))
    (pack (h.L.below lt) (h.B.below lt) h.depth h.param)

def Ready.bind (lt : Proof Δ (Internal.lower f (.unary .succ a))) :
    Proof Δ (agreesAt src a (.unary .pred r) (.unary .pred t) u v) :=
  earlier h.ih (Compare.smaller (TreeScan.underBinder h.L.fits lt) (TreeScan.underBinder h.B.fits lt))
    (pack (h.L.bind lt) (h.B.bind lt) ((h.L.deeper lt).eqTrans
      ((mapOne .succ h.depth).eqTrans (h.B.deeper lt).symmEq)) h.param)

def Ready.leaf (a : Term n) :
    Proof Δ (.eq (Library.Partial.Walk.result src a r u) (Library.Partial.Walk.result src a t v)) :=
  mapTwo (Library.Partial.Walk.op src) (.refl _) (mapTwo .pairCode h.depth h.param)
omit h in
def redirect (eq : Proof Δ (.eq f a)) (out : Proof Δ (agreesAt src a r t u v)) :
    Proof Δ (agreesAt src f r t u v) :=
  (Library.Partial.Walk.change src r u eq).eqTrans
    (out.eqTrans (Library.Partial.Walk.change src t v eq.symmEq))
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
