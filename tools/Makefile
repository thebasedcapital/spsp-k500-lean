CC      ?= cc
CFLAGS  ?= -O3 -Wall -Wextra

ifneq ($(wildcard /opt/homebrew/opt/gmp/include/gmp.h),)
  GMP_INC ?= -I/opt/homebrew/opt/gmp/include
  GMP_LIB ?= -L/opt/homebrew/opt/gmp/lib -lgmp
else
  GMP_INC ?=
  GMP_LIB ?= -lgmp
endif

all: ecpp_gmp_prep euler_gmp_prep

ecpp_gmp_prep: ecpp_gmp_prep.c
	$(CC) $(CFLAGS) $(GMP_INC) $< $(GMP_LIB) -o $@

euler_gmp_prep: euler_gmp_prep.c
	$(CC) $(CFLAGS) $(GMP_INC) $< $(GMP_LIB) -o $@

clean:
	rm -f ecpp_gmp_prep euler_gmp_prep

.PHONY: all clean
