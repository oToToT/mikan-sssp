// The main of the C++ tests: GoogleTest, with the expensive self checks of the
// reference solver turned on.
#include "reference/scaling.hpp"

#include <gtest/gtest.h>

int main(int argc, char **argv) {
  ::testing::InitGoogleTest(&argc, argv);
  mikan::detail::Scaling::self_checks = true;
  return RUN_ALL_TESTS();
}
