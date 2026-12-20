import TimeTravelZF.CertificateVaryingTest

/- Keeping the actual child derivations in these statements lets the kernel
check one erasure equation at a time, even if a child invokes a large
previously compiled equality or agreement deduction. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Varying.Direct
open Aux
variable {I : Type} {n : Nat} (env : I → Fin n → Nat) (a b : I → Nat) (G : I → Ctx)

theorem keep (H : I → Ctx)
    (h : ∀ j, ∀ A ∈ H j, A ∈ G j)
    (p : ∀ j, Der (a j) (b j) (H j))
    (g : Context env H)
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.keep (h j) (p j)).erase) :=
  UniformTree.keep g u

theorem cut (C : F)
    (h : ∀ j, F.Fits (a j) (b j) C)
    (p : ∀ j, Der (a j) (b j) (C :: G j))
    (q : ∀ j, Der (a j) (b j) (C.neg :: G j))
    (u : UniformTree env (fun j => (p j).erase))
    (v : UniformTree env (fun j => (q j).erase)) :
    UniformTree env (fun j => (Der.cut (h j) (p j) (q j)).erase) :=
  UniformTree.cut C u v

theorem unpack (C D : F)
    (h : ∀ j, C.conj D ∈ G j)
    (p : ∀ j, Der (a j) (b j) (C :: D :: G j))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.unpack (h j) (p j)).erase) :=
  UniformTree.unpack C D u

theorem split (C D : F)
    (h : ∀ j, (C.conj D).neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) (C.neg :: G j))
    (q : ∀ j, Der (a j) (b j) (D.neg :: G j))
    (u : UniformTree env (fun j => (p j).erase))
    (v : UniformTree env (fun j => (q j).erase)) :
    UniformTree env (fun j => (Der.split (h j) (p j) (q j)).erase) :=
  UniformTree.split C D u v

theorem doubleNeg (C : F)
    (h : ∀ j, C.neg.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) (C :: G j))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.doubleNeg (h j) (p j)).erase) :=
  UniformTree.doubleNeg C u

theorem witness (C : F)
    (h : ∀ j, C.ex ∈ G j)
    (p : ∀ j, Der (a j+1) (b j) (C :: (G j).map F.lift))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.witness (h j) (p j)).erase) :=
  UniformTree.witness C u

theorem witnessN (C : F)
    (h : ∀ j, C.exN ∈ G j)
    (p : ∀ j, Der (a j) (b j+1) (C :: (G j).map F.liftN))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.witnessN (h j) (p j)).erase) :=
  UniformTree.witnessN C u

theorem instanceAt (C : F) (i : Nat) (fit : ∀ j, i < a j)
    (h : ∀ j, C.ex.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) ((C.inst i).neg :: G j))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.instanceAt (fit j) (h j) (p j)).erase) :=
  UniformTree.instanceAt C i u

theorem instanceN (C : F) (i : Num) (fit : ∀ j, width i ≤ b j)
    (h : ∀ j, C.exN.neg ∈ G j)
    (p : ∀ j, Der (a j) (b j) ((C.instN i).neg :: G j))
    (u : UniformTree env (fun j => (p j).erase)) :
    UniformTree env (fun j => (Der.instanceN (fit j) (h j) (p j)).erase) :=
  UniformTree.instanceN C i u

end TimeTravelZF.Arithmetic.Certificate.Varying.Direct