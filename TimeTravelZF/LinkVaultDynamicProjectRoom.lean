import TimeTravelZF.LinkVaultDynamicProject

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
open Library.Partial
variable {ys zs : Fin 3 → Term n} {P Q : Program 3}
namespace Project
variable {op : Program 2}
structure Frame (Δ : List (Formula n)) (op : Program 2) (f r s g t k u v : Term n) where
  ih : Proof Δ (below op k u v (index f r f s g t))
  eq : Proof Δ (.eq (Rename.Target.entry op f r k) g)
  fit : Proof Δ (Internal.lower r f)
  L : Rename.Room Δ f s u
  B : Rename.Room Δ g t v
  depth : Proof Δ (.eq (Rename.depth u s) (Rename.depth v t))
  param : Proof Δ (.eq (snd u) (snd v))

def pack (eq : Proof Δ (.eq (Rename.Target.entry op f r k) g)) (fit : Proof Δ (Internal.lower r f))
    (L : Rename.Room Δ f s u) (B : Rename.Room Δ g t v)
    (depth : Proof Δ (.eq (Rename.depth u s) (Rename.depth v t)))
    (param : Proof Δ (.eq (snd u) (snd v))) : Proof Δ (conditions op f r s g t k u v) :=
  .conjIntro eq (.conjIntro fit (.conjIntro L.fits (.conjIntro L.cap
    (.conjIntro B.fits (.conjIntro B.cap (.conjIntro depth param))))))

def make (ih : Proof Δ (below op k u v (index f r f s g t)))
    (ok : Proof Δ (conditions op f r s g t k u v)) : Frame Δ op f r s g t k u v := by
  have p := Proof.conjRight (Proof.conjRight ok)
  have q := Proof.conjRight (Proof.conjRight p)
  have m := Proof.conjRight (Proof.conjRight q)
  exact ⟨ih,.conjLeft ok,.conjLeft (.conjRight ok),⟨.conjLeft p,.conjLeft (.conjRight p)⟩,
    ⟨.conjLeft q,.conjLeft (.conjRight q)⟩,.conjLeft m,.conjRight m⟩

variable (H : Frame Δ op f r s g t k u v)
include H
def Frame.weaken (P : Formula n) : Frame (P :: Δ) op f r s g t k u v :=
  ⟨PRA.under P H.ih,PRA.under P H.eq,PRA.under P H.fit,⟨PRA.under P H.L.fits,PRA.under P H.L.cap⟩,
    ⟨PRA.under P H.B.fits,PRA.under P H.B.cap⟩,PRA.under P H.depth,PRA.under P H.param⟩

def Frame.output (e : Proof Δ (.eq f a)) (d : Proof Δ (.eq (Rename.Target.entry op a r k) b)) :
    Proof Δ (.eq g b) :=
  H.eq.symmEq.eqTrans ((mapTwo (paramCourse (Rename.Target.step op))
    (mapTwo .pairCode e (.refl _)) (.refl _)).eqTrans d)

def Frame.move (e : Proof Δ (.eq f a)) (d : Proof Δ (.eq (Rename.Target.entry op a r k) b))
    (go : Frame Δ op a r s b t k u v → Proof Δ (same a s b t u v)) :
    Proof Δ (same f s g t u v) := by
  have z := H.output e d
  have key := mapTwo .pairCode (mapTwo .pairCode e (.refl r))
    (mapTwo .pairCode (mapTwo .pairCode e (.refl s)) (mapTwo .pairCode z (.refl t)))
  have ih := (mapTwo (Inputs.check (test op)) key.symmEq (.refl _)).eqTrans H.ih
  have m := go ⟨ih,d,replaceBound (.refl _) e H.fit,H.L.change e,H.B.change z,H.depth,H.param⟩
  exact (Walk.change true s u e).eqTrans (m.eqTrans (Walk.change true t v z.symmEq))
end Project
end Dynamic
end Vault
end Cert

end TreeScan.Travel.Inputs.Archive.Links

end TimeTravelZF.Aux.Replay.Numeric.Internal
