import TimeTravelZF.CertificateSessionMinimumFramePack
import TimeTravelZF.CertificateRootSlot
import TimeTravelZF.CertificatePackedDirect

set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.MinimumFold
open Program PRLogic PRA Scan Assembly
open Aux.Replay.Numeric Aux.Replay.Numeric.Internal
open ClaimCode.Path.ArithmeticRead (direct directValid)
open Template (Ambient)
open Template.Standard (Admissible)
variable {n m : Nat} {Δ : List (Formula n)}


namespace AmbientData
open PathFold.Packed.Vector (pack programFor)
open Pattern (Slots)


open Parameter
namespace FramePack


variable {w g z p : Term n} {σ : Slots n m} {S : Slot n}

theorem substitute (m d : Nat) (p : Term n) (ρ : Fin n → Term 2) :
    PathFold.Packed.Rename.slot ρ (readSlot m d p) = readSlot m d (p.subst ρ) := by
  unfold PathFold.Packed.Rename.slot readSlot
  congr 1
  · funext i
    simp only [RootCode.guardThree,RootCode.guardTerm,Term.subst_ternary,Term.subst_binary,
      fieldSub,Inaccessible.Deduction.Permanent.Merge.Reserve.History.numberSubst]
  · funext i
    change (unary m p i).subst ρ = unary m (p.subst ρ) i
    unfold unary
    split
    · exact fieldSub _ _ _ _
    · exact Term.subst_zero _

structure Decoded (Δ : List (Formula n)) (m : Nat) (p w g : Term n) (σ : Slots n m) (S : Slot n) where
  width : Proof Δ (.eq (.unary (decoder m).width p) w)
  context : Proof Δ (.eq (.unary (decoder m).context p) g)
  args : ∀ d i, Proof Δ (.eq ((decoder m).slots p d i) (σ d i))
  symbols : Slot.Agreement Δ (readSlot m S.arity p) S

def decode (h : Layout S) (ok : S.Good Δ) (v : Admissible Δ σ w)
    (ctx : Proof Δ (envOk w g)) (e : Proof Δ (.eq p (inputs w g z σ S))) :
    Decoded Δ m p w g σ S where
  width := (mapOne _ e).eqTrans (widthEq w g (pack (vector S z)) σ)
  context := (mapOne _ e).eqTrans (contextEq w g (pack (vector S z)) σ ctx)
  args d i := by
    induction d with
    | zero =>
      exact (mapOne ((decoder m).cell i) e).eqTrans (argumentEq w g (pack (vector S z)) σ v i)
    | succ d ih =>
      have r := ((decoder m).env (Δ := Δ) p).stable
      exact (r.shift d 0 (Nat.zero_le _) i).symmEq.eqTrans
        ((Template.Root.congr .shift .zero ih).eqTrans (v.stable.shift d 0 (Nat.zero_le _) i))
  symbols := agreement h ok e

def Decoded.form (h : Decoded Δ m p w g σ S) (A : Formula m) :
    Proof Δ (.eq ((readSlot m S.arity p).form ((decoder m).slots p) A) (S.form σ A)) :=
  h.symbols.formulas _ _ h.args A

end FramePack
end AmbientData
end TimeTravelZF.Arithmetic.Certificate.MinimumFold