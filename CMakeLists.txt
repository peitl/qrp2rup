cmake_minimum_required(VERSION 3.10)
project(qrp2rup)

# optimized by default (also for an existing build directory configured
# without a build type); -DCMAKE_BUILD_TYPE=Debug for assertions
if (NOT CMAKE_BUILD_TYPE)
	set(CMAKE_BUILD_TYPE Release CACHE STRING "Build type" FORCE)
endif ()
message(STATUS "build type: ${CMAKE_BUILD_TYPE}")

set(CMAKE_CXX_FLAGS "${CMAKE_CXX_FLAGS} -Wall")
if (STATIC)
	message(STATUS "static build")
	set(CMAKE_CXX_FLAGS "${CMAKE_CXX_FLAGS} -static -static-libgcc -static-libstdc++")
endif ()

add_subdirectory(src)
