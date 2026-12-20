import TimeTravelZF.CertificateAssembly
import TimeTravelZF.TripAgreementWidthCourse

/-! Course recursion on a syntax code and its ambient width. A binder
can increase the width by one. A composition can switch to the arity
written next to the inner function. Both moves decrease the key. -/
set_option autoImplicit false
namespace TimeTravelZF.Arithmetic.Certificate.Indexed
open Program Stopping Coding
open Aux.Replay.Numeric.Internal.TreeScan.Travel.Agreement

def key (x w : Nat) := pair x (x + (x+w))
abbrev X := WidthScan.sourceP
abbrev W := WidthScan.widthP
abbrev fetch := WidthScan.readP
def address : Program 2 := WidthScan.address (.proj 0) (.proj 1)
def scan (s : Program 2) := (course s).apply₁ address
def atKey (s : Program 2) (x w : Nat) := (scan s).eval (two x w)
def env (s : Program 2) (x w : Nat) := two (key x w) ((table s).eval (Fin.cases (key x w) Fin.elim0))

theorem addrEq (a b : Program 2) (ρ : Fin 2 → Nat) :
    (WidthScan.address a b).eval ρ = key (a.eval ρ) (b.eval ρ) := by
  simp only [WidthScan.address,key,app₂,eval_pairCode,eval_add]

theorem evalScan (s : Program 2) (x w : Nat) :
    atKey s x w = s.eval (env s x w) := by
  rw [atKey,scan,app₁,address,addrEq,Program.project,Program.project,first₂,last₂]
  unfold env
  rw [eval_course]

theorem source (s : Program 2) (x w : Nat) : X.eval (env s x w) = x := by
  rw [X,WidthScan.sourceP,app₁,Program.project,eval_leftCode]
  change (unpair (pair x (x + (x+w)))).1 = x
  simp

theorem width (s : Program 2) (x w : Nat) : W.eval (env s x w) = w := by
  have e : WidthScan.sourceP.eval (env s x w) = x := source s x w
  have r : (rightCode.apply₁ (.proj 0)).eval (env s x w) = x + (x+w) := by
    rw [app₁,Program.project,eval_rightCode]
    change (unpair (pair x (x + (x+w)))).2 = _
    simp
  rw [W,WidthScan.widthP,app₂,app₂,r,e,eval_sub,eval_sub]
  omega

theorem lookup {s a b : Program 2} {x w y v : Nat}
    (u : a.eval (env s x w) = y) (d : b.eval (env s x w) = v)
    (lt : key y v < key x w) :
    (fetch a b).eval (env s x w) = atKey s y v := by
  rw [fetch,WidthScan.readP,app₃,addrEq,u,d,Program.project,Program.project]
  unfold atKey scan
  rw [app₁,address,addrEq,Program.project,Program.project,first₂,last₂]
  unfold env
  rw [first₂,last₂,eval_readTable s lt]

theorem smaller {x w y v : Nat} (u : y < x) (r : y + (y+v) < x + (x+w)) :
    key y v < key x w := by
  let a := y + (y + v)
  let b := x + (x + w)
  have e : a + 1 ≤ b := r
  have m := Nat.mul_le_mul e e
  have q : y ≤ a := by unfold a; omega
  have t : x < b := by unfold b; omega
  change pair y a < pair x b
  unfold pair
  rw [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at m
  by_cases e : y = a
  · rw [e]; simp only [t,Nat.lt_irrefl,↓reduceIte]; omega
  · have p : y < a := by omega
    simp only [t,p,↓reduceIte]; omega

theorem fixed {x y : Nat} (w : Nat) (u : y < x) : key y w < key x w :=
  smaller u (by omega)

theorem deeper {x y : Nat} (w : Nat) (u : y < x) : key y (w+1) < key x w :=
  smaller u (by omega)

theorem both (x y : Nat) : x+y < node x y := by
  unfold node pair
  split
  next h => have := Nat.mul_le_mul_left y (show 1 ≤ y by omega); rw [Nat.mul_one] at this; omega
  next => omega

theorem inside {x y q : Nat} (w : Nat) (u : y+q < x) : key y q < key x w :=
  smaller (by omega) (by omega)

end TimeTravelZF.Arithmetic.Certificate.Indexed